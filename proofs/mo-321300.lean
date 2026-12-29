import OMAStatements.S_mo_321300

import Mathlib

/-!
# mo-321300: expansion of rho(r) for large r, and of its inverse

Forward part: for r > b, rho = b·Σ a_k G_k(r/b) with a_k = (1/2)_k/k! and G_k(x) = (x^(1−sk) − 1)/(1 − sk) (log x at
sk = 1), s = 1 − q: both sides have the derivative (1 − x^(−s))^(−1/2) in x (binomial series, termwise) and vanish at 1⁺.
The tail after K terms is O(x^(1−sK)); the constant vanishes at q = −1 and q = 1/3.
Inverse part: rho(r) − r = o(r), so R ~ y; then R^a − y^a − a·y^(a−1)(R − y) = o(y^(a−1)(R − y)) and a second pass per case.
-/

namespace Mo321300Corrected
open OMA.S_mo_321300 Filter Asymptotics

theorem p551_rpow_o (a c : ℝ) (h : a < c) :
    (fun y : ℝ => y ^ a) =o[atTop] (fun y : ℝ => y ^ c) := by
  have h1 : Tendsto (fun y : ℝ => y ^ (-(c - a))) atTop (nhds 0) := tendsto_rpow_neg_atTop (by linarith)
  have h2 : (fun y : ℝ => y ^ (-(c - a))) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).2 h1
  have h3 := h2.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ => y ^ c) atTop)
  refine h3.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [← Real.rpow_add hy]
    congr 1
    ring
  · exact Filter.Eventually.of_forall fun y => one_mul _

theorem p551_rpow_o_id (a : ℝ) (h : a < 1) :
    (fun y : ℝ => y ^ a) =o[atTop] (fun y : ℝ => y) :=
  (p551_rpow_o a 1 h).congr_right (fun y => Real.rpow_one y)

theorem p551_const_o_rpow (C a : ℝ) (h : 0 < a) :
    (fun _ : ℝ => C) =o[atTop] (fun y : ℝ => y ^ a) :=
  Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop h)))

theorem p551_const_o_id (C : ℝ) : (fun _ : ℝ => C) =o[atTop] (fun y : ℝ => y) :=
  Asymptotics.isLittleO_const_id_atTop C

theorem p551_logb_eq (b : ℝ) (hb : 0 < b) :
    (fun y : ℝ => Real.log (y / b)) =ᶠ[atTop] (fun y : ℝ => Real.log y - Real.log b) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact Real.log_div hy.ne' hb.ne'

theorem p551_logb_o_id (b : ℝ) (hb : 0 < b) :
    (fun y : ℝ => Real.log (y / b)) =o[atTop] (fun y : ℝ => y) :=
  (Real.isLittleO_log_id_atTop.sub (p551_const_o_id (Real.log b))).congr' (p551_logb_eq b hb).symm
    Filter.EventuallyEq.rfl

theorem p551_logb_o_rpow (b a : ℝ) (hb : 0 < b) (ha : 0 < a) :
    (fun y : ℝ => Real.log (y / b)) =o[atTop] (fun y : ℝ => y ^ a) :=
  ((isLittleO_log_rpow_atTop ha).sub (p551_const_o_rpow (Real.log b) a ha)).congr' (p551_logb_eq b hb).symm
    Filter.EventuallyEq.rfl

theorem p551_one_o_logb (b C : ℝ) (hb : 0 < b) :
    (fun _ : ℝ => C) =o[atTop] (fun y : ℝ => Real.log (y / b)) :=
  Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
    (Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const hb tendsto_id))))

theorem p551_ratio (f R : ℝ → ℝ) (hf : (fun r : ℝ => f r - r) =o[atTop] (fun r : ℝ => r))
    (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y) :
    Tendsto (fun y : ℝ => R y / y) atTop (nhds 1) := by
  have h1 : (fun y : ℝ => f (R y) - R y) =o[atTop] R := hf.comp_tendsto hR
  have h2 : (fun y : ℝ => y - R y) =o[atTop] R :=
    h1.congr' (hinv.mono fun y hy => by simp only [hy]) Filter.EventuallyEq.rfl
  have h3 : Asymptotics.IsEquivalent atTop (fun y : ℝ => y) R := h2
  exact (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ne_atTop (0 : ℝ))).1 h3.symm

theorem p551_pos (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) :
    ∀ᶠ y in atTop, 0 < y ∧ 0 < R y := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_const_lt zero_lt_one] with y hy hφ
  refine ⟨hy, ?_⟩
  have := mul_pos hφ hy
  rwa [div_mul_cancel₀ _ hy.ne'] at this

theorem p551_pow (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) (a : ℝ) :
    (fun y : ℝ => (R y) ^ a - y ^ a) =o[atTop] (fun y : ℝ => y ^ a) := by
  have h1 : Tendsto (fun y : ℝ => (R y / y) ^ a - 1) atTop (nhds 0) := by
    have := (h.rpow_const (p := a) (Or.inl one_ne_zero)).sub_const 1
    simpa only [Real.one_rpow, sub_self] using this
  have h2 : (fun y : ℝ => (R y / y) ^ a - 1) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 h1
  have h3 := h2.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ => y ^ a) atTop)
  refine h3.congr' ?_ ?_
  · filter_upwards [p551_pos R h] with y hy
    rw [Real.div_rpow hy.2.le hy.1.le, sub_mul, one_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy.1 a).ne']
  · exact Filter.Eventually.of_forall fun y => one_mul _

theorem p551_pow_O (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) (a : ℝ) :
    (fun y : ℝ => (R y) ^ a) =O[atTop] (fun y : ℝ => y ^ a) :=
  ((p551_pow R h a).isBigO.add (Asymptotics.isBigO_refl (fun y : ℝ => y ^ a) atTop)).congr_left
    (fun _ => sub_add_cancel _ _)

theorem p551_lin (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) (a : ℝ) :
    (fun y : ℝ => (R y) ^ a - y ^ a - a * y ^ (a - 1) * (R y - y))
      =o[atTop] (fun y : ℝ => y ^ (a - 1) * (R y - y)) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ a) (a * (1 : ℝ) ^ (a - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have h0 := (hasDerivAt_iff_isLittleO.1 hd).comp_tendsto h
  have h3 := h0.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ => y ^ a) atTop)
  refine h3.congr' ?_ ?_
  · filter_upwards [p551_pos R h] with y hy
    simp only [Function.comp_apply, Real.one_rpow, smul_eq_mul, mul_one]
    rw [Real.div_rpow hy.2.le hy.1.le]
    have e : y ^ a = y ^ (a - 1) * y := by
      rw [← Real.rpow_add_one hy.1.ne', sub_add_cancel]
    have hy1 := (Real.rpow_pos_of_pos hy.1 (a - 1)).ne'
    have hy0 := hy.1.ne'
    rw [e]
    field_simp
  · filter_upwards [p551_pos R h] with y hy
    simp only [Function.comp_apply]
    have e : y ^ a = y ^ (a - 1) * y := by
      rw [← Real.rpow_add_one hy.1.ne', sub_add_cancel]
    have hy0 := hy.1.ne'
    rw [e]
    field_simp

theorem p551_log (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) (b : ℝ) (hb : 0 < b) :
    (fun y : ℝ => Real.log (R y / b) - Real.log (y / b)) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have h1 : Tendsto (fun y : ℝ => Real.log (R y / y)) atTop (nhds 0) := by
    have := h.log one_ne_zero
    rwa [Real.log_one] at this
  refine ((Asymptotics.isLittleO_one_iff ℝ).2 h1).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [p551_pos R h] with y hy
  rw [Real.log_div hy.2.ne' hy.1.ne', Real.log_div hy.2.ne' hb.ne', Real.log_div hy.1.ne' hb.ne']
  ring

theorem p551_logR_O (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) (b : ℝ) (hb : 0 < b) :
    (fun y : ℝ => Real.log (R y / b)) =O[atTop] (fun y : ℝ => Real.log (y / b)) :=
  ((((p551_log R h b hb).trans (p551_one_o_logb b 1 hb)).isBigO).add
    (Asymptotics.isBigO_refl (fun y : ℝ => Real.log (y / b)) atTop)).congr_left (fun _ => sub_add_cancel _ _)

theorem p551_comp_o (f R G s : ℝ → ℝ) (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - G r) =o[atTop] s) :
    (fun y : ℝ => y - G (R y)) =o[atTop] (fun y : ℝ => s (R y)) :=
  (hf.comp_tendsto hR).congr' (hinv.mono fun y hy => by simp only [Function.comp_apply, hy])
    Filter.EventuallyEq.rfl

theorem p551_comp_O (f R G s : ℝ → ℝ) (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - G r) =O[atTop] s) :
    (fun y : ℝ => y - G (R y)) =O[atTop] (fun y : ℝ => s (R y)) :=
  (hf.comp_tendsto hR).congr' (hinv.mono fun y hy => by simp only [Function.comp_apply, hy])
    Filter.EventuallyEq.rfl

theorem p551_diff_pow (R : ℝ → ℝ) (h : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1)) (a e : ℝ)
    (hD : (fun y : ℝ => R y - y) =O[atTop] (fun y : ℝ => y ^ e)) :
    (fun y : ℝ => (R y) ^ a - y ^ a) =O[atTop] (fun y : ℝ => y ^ (a - 1 + e)) := by
  have h1 : (fun y : ℝ => y ^ (a - 1) * (R y - y)) =O[atTop] (fun y : ℝ => y ^ (a - 1 + e)) := by
    refine ((Asymptotics.isBigO_refl (fun y : ℝ => y ^ (a - 1)) atTop).mul hD).congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.rpow_add hy]
  have h2 := ((p551_lin R h a).isBigO.trans h1).add (h1.const_mul_left a)
  refine h2.congr_left (fun y => ?_)
  ring

theorem p551_caseA (f R : ℝ → ℝ) (q C c : ℝ) (hq : q < 0)
    (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - (r + C + c * r ^ q)) =O[atTop] (fun r : ℝ => r ^ (2 * q - 1))) :
    (fun y : ℝ => R y - (y - C - c * y ^ q)) =o[atTop] (fun y : ℝ => y ^ q) := by
  have hφ : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1) := by
    refine p551_ratio f R ?_ hR hinv
    have := ((hf.trans_isLittleO (p551_rpow_o_id (2 * q - 1) (by linarith))).add (p551_const_o_id C)).add
      ((p551_rpow_o_id q (by linarith)).const_mul_left c)
    exact this.congr_left (fun r => by ring)
  have h1 : (fun y : ℝ => y - (R y + C + c * (R y) ^ q)) =o[atTop] (fun y : ℝ => y ^ q) :=
    ((p551_comp_O f R (fun r => r + C + c * r ^ q) (fun r => r ^ (2 * q - 1)) hR hinv hf).trans
      (p551_pow_O R hφ (2 * q - 1))).trans_isLittleO (p551_rpow_o (2 * q - 1) q (by linarith))
  have h2 := (p551_pow R hφ q).const_mul_left c
  exact (h1.neg_left.sub h2).congr_left (fun y => by ring)

theorem p551_caseLog0 (f R : ℝ → ℝ) (b β C : ℝ) (hb : 0 < b)
    (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - (r + β * Real.log (r / b) + C)) =o[atTop] (fun _ : ℝ => (1 : ℝ))) :
    (fun y : ℝ => R y - (y - β * Real.log (y / b) - C)) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have hφ : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1) := by
    refine p551_ratio f R ?_ hR hinv
    have := ((hf.trans (p551_const_o_id 1)).add ((p551_logb_o_id b hb).const_mul_left β)).add
      (p551_const_o_id C)
    exact this.congr_left (fun r => by ring)
  have h1 : (fun y : ℝ => y - (R y + β * Real.log (R y / b) + C)) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
    p551_comp_o f R (fun r => r + β * Real.log (r / b) + C) (fun _ => 1) hR hinv hf
  have h2 := (p551_log R hφ b hb).const_mul_left β
  exact (h1.neg_left.sub h2).congr_left (fun y => by ring)

theorem p551_caseB (f R : ℝ → ℝ) (q C c : ℝ) (hq0 : 0 < q) (hq : q < 1 / 2)
    (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - (r + c * r ^ q + C)) =o[atTop] (fun _ : ℝ => (1 : ℝ))) :
    (fun y : ℝ => R y - (y - c * y ^ q - C)) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have hφ : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1) := by
    refine p551_ratio f R ?_ hR hinv
    have := ((hf.trans (p551_const_o_id 1)).add ((p551_rpow_o_id q (by linarith)).const_mul_left c)).add
      (p551_const_o_id C)
    exact this.congr_left (fun r => by ring)
  have h1 : (fun y : ℝ => y - (R y + c * (R y) ^ q + C)) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
    p551_comp_o f R (fun r => r + c * r ^ q + C) (fun _ => 1) hR hinv hf
  have hD : (fun y : ℝ => R y - y) =O[atTop] (fun y : ℝ => y ^ q) := by
    have := ((h1.trans (p551_const_o_rpow 1 q hq0)).isBigO.neg_left.sub
      ((p551_pow_O R hφ q).const_mul_left c)).sub (p551_const_o_rpow C q hq0).isBigO
    exact this.congr_left (fun y => by ring)
  have h2 : (fun y : ℝ => (R y) ^ q - y ^ q) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have h3 := (p551_diff_pow R hφ q q hD).trans_isLittleO (p551_rpow_o (q - 1 + q) 0 (by linarith))
    exact h3.congr_right (fun y => Real.rpow_zero y)
  exact (h1.neg_left.sub (h2.const_mul_left c)).congr_left (fun y => by ring)

theorem p551_caseLogHalf (f R : ℝ → ℝ) (b q c β : ℝ) (hb : 0 < b) (hq0 : 0 < q) (hq2 : q - 1 + q = 0)
    (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - (r + c * r ^ q + β * Real.log (r / b)))
      =o[atTop] (fun r : ℝ => Real.log (r / b))) :
    (fun y : ℝ => R y - (y - c * y ^ q - β * Real.log (y / b)))
      =o[atTop] (fun y : ℝ => Real.log (y / b)) := by
  have hφ : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1) := by
    refine p551_ratio f R ?_ hR hinv
    have := ((hf.trans (p551_logb_o_id b hb)).add ((p551_rpow_o_id q (by linarith)).const_mul_left c)).add
      ((p551_logb_o_id b hb).const_mul_left β)
    exact this.congr_left (fun r => by ring)
  have h1 : (fun y : ℝ => y - (R y + c * (R y) ^ q + β * Real.log (R y / b)))
      =o[atTop] (fun y : ℝ => Real.log (y / b)) :=
    (p551_comp_o f R (fun r => r + c * r ^ q + β * Real.log (r / b)) (fun r => Real.log (r / b))
      hR hinv hf).trans_isBigO (p551_logR_O R hφ b hb)
  have hlq := p551_logb_o_rpow b q hb hq0
  have hD : (fun y : ℝ => R y - y) =O[atTop] (fun y : ℝ => y ^ q) := by
    have := ((h1.trans hlq).isBigO.neg_left.sub ((p551_pow_O R hφ q).const_mul_left c)).sub
      (((p551_logR_O R hφ b hb).trans hlq.isBigO).const_mul_left β)
    exact this.congr_left (fun y => by ring)
  have h2 : (fun y : ℝ => (R y) ^ q - y ^ q) =o[atTop] (fun y : ℝ => Real.log (y / b)) := by
    have h3 := p551_diff_pow R hφ q q hD
    rw [hq2] at h3
    exact (h3.congr_right (fun y => Real.rpow_zero y)).trans_isLittleO (p551_one_o_logb b 1 hb)
  have h4 := ((p551_log R hφ b hb).trans (p551_one_o_logb b 1 hb)).const_mul_left β
  exact ((h1.neg_left.sub (h2.const_mul_left c)).sub h4).congr_left (fun y => by ring)

theorem p551_caseC (f R : ℝ → ℝ) (q p c B : ℝ) (hq : q < 1) (hp : q - 1 + q = p)
    (hR : Tendsto R atTop atTop) (hinv : ∀ᶠ y in atTop, f (R y) = y)
    (hf : (fun r : ℝ => f r - (r + c * r ^ q + B * r ^ p)) =o[atTop] (fun r : ℝ => r ^ p)) :
    (fun y : ℝ => R y - (y - c * y ^ q + (c * c * q - B) * y ^ p)) =o[atTop] (fun y : ℝ => y ^ p) := by
  have hpq : p < q := by linarith
  have hφ : Tendsto (fun y : ℝ => R y / y) atTop (nhds 1) := by
    refine p551_ratio f R ?_ hR hinv
    have := ((hf.trans (p551_rpow_o_id p (by linarith))).add ((p551_rpow_o_id q hq).const_mul_left c)).add
      ((p551_rpow_o_id p (by linarith)).const_mul_left B)
    exact this.congr_left (fun r => by ring)
  have h1 : (fun y : ℝ => y - (R y + c * (R y) ^ q + B * (R y) ^ p)) =o[atTop] (fun y : ℝ => y ^ p) :=
    (p551_comp_o f R (fun r => r + c * r ^ q + B * r ^ p) (fun r => r ^ p) hR hinv hf).trans_isBigO
      (p551_pow_O R hφ p)
  have hpo := p551_rpow_o p q hpq
  have hD : (fun y : ℝ => R y - y + c * y ^ q) =o[atTop] (fun y : ℝ => y ^ q) := by
    have := ((h1.trans hpo).neg_left.sub ((p551_pow R hφ q).const_mul_left c)).sub
      (((p551_pow_O R hφ p).trans_isLittleO hpo).const_mul_left B)
    exact this.congr_left (fun y => by ring)
  have hDO : (fun y : ℝ => R y - y) =O[atTop] (fun y : ℝ => y ^ q) :=
    (hD.isBigO.sub ((Asymptotics.isBigO_refl (fun y : ℝ => y ^ q) atTop).const_mul_left c)).congr_left
      (fun y => by ring)
  have hmul : (fun y : ℝ => y ^ (q - 1) * y ^ q) =ᶠ[atTop] (fun y : ℝ => y ^ p) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [← Real.rpow_add hy, hp]
  have hL : (fun y : ℝ => (R y) ^ q - y ^ q - q * y ^ (q - 1) * (R y - y)) =o[atTop] (fun y : ℝ => y ^ p) :=
    (p551_lin R hφ q).trans_isBigO
      (((Asymptotics.isBigO_refl (fun y : ℝ => y ^ (q - 1)) atTop).mul hDO).congr' Filter.EventuallyEq.rfl hmul)
  have hM : (fun y : ℝ => y ^ (q - 1) * (R y - y + c * y ^ q)) =o[atTop] (fun y : ℝ => y ^ p) :=
    ((Asymptotics.isBigO_refl (fun y : ℝ => y ^ (q - 1)) atTop).mul_isLittleO hD).congr'
      Filter.EventuallyEq.rfl hmul
  have hQ : (fun y : ℝ => (R y) ^ q - y ^ q + c * q * y ^ p) =o[atTop] (fun y : ℝ => y ^ p) := by
    refine (hL.add (hM.const_mul_left q)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hmul] with y hy
    rw [← hy]
    ring
  have hP := (p551_pow R hφ p).const_mul_left B
  exact ((h1.neg_left.sub (hQ.const_mul_left c)).sub hP).congr_left (fun y => by ring)

theorem p551_inv (b q : ℝ) (hb : 0 < b) (hq1 : q < 1)
    (hfw : (q < 0 → q ≠ -1 →
      (fun r : ℝ => rho b q r - (r + constantTerm b q + firstPowerTerm b q r))
        =O[atTop] (fun r : ℝ => r ^ (2 * q - 1))) ∧
    (q = -1 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r - (b ^ 4 / 8) * r ^ (-3 : ℝ)))
        =o[atTop] (fun r : ℝ => r ^ (-3 : ℝ))) ∧
    (q = 0 →
      (fun r : ℝ => rho b q r - (r + b / 2 * Real.log (r / b) + constantTerm b q))
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    (0 < q → q < 1 / 2 → q ≠ 1 / 3 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r + constantTerm b q))
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    (q = 1 / 3 →
      (fun r : ℝ => rho b q r -
        (r + firstPowerTerm b q r - (9 * b ^ (4 / 3 : ℝ) / 8) * r ^ (-1 / 3 : ℝ)))
        =o[atTop] (fun r : ℝ => r ^ (-1 / 3 : ℝ))) ∧
    (q = 1 / 2 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r + (3 * b / 8) * Real.log (r / b)))
        =o[atTop] (fun r : ℝ => Real.log (r / b))) ∧
    (1 / 2 < q →
      (fun r : ℝ => rho b q r -
        (r + firstPowerTerm b q r + (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))) *
          r ^ (2 * q - 1)))
        =o[atTop] (fun r : ℝ => r ^ (2 * q - 1)))) :
    ∀ R : ℝ → ℝ, Tendsto R atTop atTop →
      (∀ᶠ y in atTop, rho b q (R y) = y) →
      (q < 0 → q ≠ -1 →
        (fun y : ℝ => R y - (y - constantTerm b q - firstPowerTerm b q y))
          =o[atTop] (fun y : ℝ => y ^ q)) ∧
      (q = -1 →
        (fun y : ℝ => R y - (y - firstPowerTerm b q y - (b ^ 4 / 8) * y ^ (-3 : ℝ)))
          =o[atTop] (fun y : ℝ => y ^ (-3 : ℝ))) ∧
      (q = 0 →
        (fun y : ℝ => R y - (y - b / 2 * Real.log (y / b) - constantTerm b q))
          =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
      (0 < q → q < 1 / 2 → q ≠ 1 / 3 →
        (fun y : ℝ => R y - (y - firstPowerTerm b q y - constantTerm b q))
          =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
      (q = 1 / 3 →
        (fun y : ℝ => R y -
          (y - firstPowerTerm b q y + (15 * b ^ (4 / 3 : ℝ) / 8) * y ^ (-1 / 3 : ℝ)))
          =o[atTop] (fun y : ℝ => y ^ (-1 / 3 : ℝ))) ∧
      (q = 1 / 2 →
        (fun y : ℝ => R y - (y - firstPowerTerm b q y - (3 * b / 8) * Real.log (y / b)))
          =o[atTop] (fun y : ℝ => Real.log (y / b))) ∧
      (1 / 2 < q →
        (fun y : ℝ => R y -
          (y - firstPowerTerm b q y +
            ((q - 2) * b ^ (2 * (1 - q)) / (8 * q * (2 * q - 1))) * y ^ (2 * q - 1)))
          =o[atTop] (fun y : ℝ => y ^ (2 * q - 1))) := by
  intro R hR hinv
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq hne
    exact p551_caseA (rho b q) R q (constantTerm b q) (b ^ (1 - q) / (2 * q)) hq hR hinv (f1 hq hne)
  · intro hq
    subst hq
    have e : b ^ ((1 : ℝ) - -1) = b ^ 2 := by
      rw [show ((1 : ℝ) - -1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hk : b ^ ((1 : ℝ) - -1) / (2 * -1) * (b ^ ((1 : ℝ) - -1) / (2 * -1)) * -1 - -(b ^ 4 / 8)
        = -(b ^ 4 / 8) := by
      rw [e]
      ring
    have h := p551_caseC (rho b (-1)) R (-1) (-3) (b ^ ((1 : ℝ) - -1) / (2 * -1)) (-(b ^ 4 / 8))
      (by norm_num) (by norm_num) hR hinv
      ((f2 rfl).congr_left (fun r => by simp only [firstPowerTerm]; ring))
    refine h.congr_left (fun y => ?_)
    simp only [firstPowerTerm]
    linear_combination (-(y ^ (-3 : ℝ))) * hk
  · intro hq
    subst hq
    exact p551_caseLog0 (rho b 0) R b (b / 2) (constantTerm b 0) hb hR hinv (f3 rfl)
  · intro h0 h12 hne
    exact p551_caseB (rho b q) R q (constantTerm b q) (b ^ (1 - q) / (2 * q)) h0 h12 hR hinv (f4 h0 h12 hne)
  · intro hq
    subst hq
    have e : b ^ ((1 : ℝ) - 1 / 3) * b ^ ((1 : ℝ) - 1 / 3) = b ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hb]
      norm_num
    have hk : b ^ ((1 : ℝ) - 1 / 3) / (2 * (1 / 3)) * (b ^ ((1 : ℝ) - 1 / 3) / (2 * (1 / 3))) * (1 / 3)
        - -(9 * b ^ (4 / 3 : ℝ) / 8) = 15 * b ^ (4 / 3 : ℝ) / 8 := by
      rw [← e]
      ring
    have h := p551_caseC (rho b (1 / 3)) R (1 / 3) (-1 / 3) (b ^ ((1 : ℝ) - 1 / 3) / (2 * (1 / 3)))
      (-(9 * b ^ (4 / 3 : ℝ) / 8)) (by norm_num) (by norm_num) hR hinv
      ((f5 rfl).congr_left (fun r => by simp only [firstPowerTerm]; ring))
    refine h.congr_left (fun y => ?_)
    simp only [firstPowerTerm]
    linear_combination (-(y ^ (-1 / 3 : ℝ))) * hk
  · intro hq
    subst hq
    exact p551_caseLogHalf (rho b (1 / 2)) R b (1 / 2) (b ^ ((1 : ℝ) - 1 / 2) / (2 * (1 / 2))) (3 * b / 8) hb
      (by norm_num) (by norm_num) hR hinv (f6 rfl)
  · intro h12
    have hq0 : q ≠ 0 := by linarith
    have hq2 : 2 * q - 1 ≠ 0 := by linarith
    have e : b ^ (1 - q) * b ^ (1 - q) = b ^ (2 * (1 - q)) := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    have hk : b ^ (1 - q) / (2 * q) * (b ^ (1 - q) / (2 * q)) * q
        - 3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))
        = (q - 2) * b ^ (2 * (1 - q)) / (8 * q * (2 * q - 1)) := by
      have h4 : 2 * q * (2 * q) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) (mul_ne_zero two_ne_zero hq0)
      have h8 : 8 * (2 * q - 1) ≠ 0 := mul_ne_zero (by norm_num) hq2
      have h9 : 8 * q * (2 * q - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq0) hq2
      rw [div_mul_div_comm, e, div_mul_eq_mul_div, div_sub_div _ _ h4 h8, div_eq_div_iff (mul_ne_zero h4 h8) h9]
      ring
    have h := p551_caseC (rho b q) R q (2 * q - 1) (b ^ (1 - q) / (2 * q))
      (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))) hq1 (by ring) hR hinv (f7 h12)
    rw [hk] at h
    exact h

noncomputable def p551_a (k : ℕ) : ℝ := (ascPochhammer ℝ k).eval (1 / 2) / (k.factorial : ℝ)

theorem p551_a_zero : p551_a 0 = 1 := by
  simp only [p551_a, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, div_one]

theorem p551_a_succ (k : ℕ) : p551_a (k + 1) = p551_a k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
  have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [p551_a, p551_a, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 hk) (mul_ne_zero hk h2)]
  ring

theorem p551_a_pos (k : ℕ) : 0 < p551_a k := by
  induction k with
  | zero => rw [p551_a_zero]; exact one_pos
  | succ n ih => rw [p551_a_succ]; positivity

theorem p551_a_sq (k : ℕ) : p551_a k ^ 2 * (2 * (k : ℝ) + 1) ≤ 1 := by
  induction k with
  | zero => rw [p551_a_zero]; norm_num
  | succ n ih =>
    have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e : p551_a (n + 1) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)
        = (p551_a n ^ 2 * (2 * (n : ℝ) + 1)) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) ^ 2) := by
      rw [p551_a_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    rw [e]
    have h3 : (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h4 : 0 ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) ^ 2 := by positivity
    calc p551_a n ^ 2 * (2 * (n : ℝ) + 1) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) ^ 2)
        ≤ 1 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) ^ 2) :=
          mul_le_mul_of_nonneg_right ih h4
      _ ≤ 1 := by rw [one_mul]; exact h3

theorem p551_a_sqrt (k : ℕ) : p551_a k * Real.sqrt (k : ℝ) ≤ 1 := by
  have ha := p551_a_pos k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs := Real.sqrt_nonneg (k : ℝ)
  have hss : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k := Real.mul_self_sqrt hk
  have h1 := p551_a_sq k
  have h2 : (p551_a k * Real.sqrt (k : ℝ)) ^ 2 ≤ 1 := by
    have : (p551_a k * Real.sqrt (k : ℝ)) ^ 2 = p551_a k ^ 2 * (k : ℝ) := by
      rw [mul_pow, sq (Real.sqrt (k : ℝ)), hss]
    rw [this]
    nlinarith [sq_nonneg (p551_a k)]
  have h0 : 0 ≤ p551_a k * Real.sqrt (k : ℝ) := mul_nonneg ha.le hs
  exact le_of_not_gt fun h => by nlinarith

theorem p551_a_tendsto : Tendsto p551_a atTop (nhds 0) := by
  have hg : Tendsto (fun k : ℕ => (Real.sqrt (k : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => (p551_a_pos k).le) ?_ hg
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  rw [← one_div, le_div_iff₀ hs]
  exact p551_a_sqrt k

theorem p551_summ (s : ℝ) (hs : 0 < s) : Summable (fun k : ℕ => p551_a k / (s * (k : ℝ) - 1)) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => (2 / s) * (1 / (k : ℝ) ^ (3 / 2 : ℝ)))
    ((Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left _) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 / s)), eventually_gt_atTop 0] with k hk hk0
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have h2 : 2 / s ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
  have h3 : 2 ≤ s * (k : ℝ) := by
    have := (div_le_iff₀ hs).1 h2
    linarith
  have hsq : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkpos
  have e : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have ha := p551_a_pos k
  have h4 := p551_a_sqrt k
  have hd : 0 < s * (k : ℝ) - 1 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha.le hd.le), e, ← mul_div_assoc, mul_one,
    div_div, div_le_div_iff₀ hd (mul_pos hs (mul_pos hkpos hsq))]
  have h5 : p551_a k * (s * ((k : ℝ) * Real.sqrt (k : ℝ))) = (p551_a k * Real.sqrt (k : ℝ)) * (s * (k : ℝ)) := by
    ring
  rw [h5]
  have h6 : (p551_a k * Real.sqrt (k : ℝ)) * (s * (k : ℝ)) ≤ 1 * (s * (k : ℝ)) :=
    mul_le_mul_of_nonneg_right h4 (by linarith)
  linarith

theorem p551_const_eq (b q : ℝ) :
    constantTerm b q = b * ∑' k : ℕ, p551_a k / ((1 - q) * (k : ℝ) - 1) := by
  unfold constantTerm p551_a
  simp only [div_mul_eq_div_div]

theorem p551_psum_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), p551_a k / (((1 : ℝ) - -1) * (k : ℝ) - 1) = -p551_a n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, p551_a_zero]
    norm_num
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have e : ((1 : ℝ) - -1) * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by
      push_cast
      ring
    rw [Finset.sum_range_succ, ih, e, p551_a_succ]
    field_simp
    ring

theorem p551_const_m1 (b : ℝ) : constantTerm b (-1) = 0 := by
  rw [p551_const_eq]
  have hs : Summable (fun k : ℕ => p551_a k / (((1 : ℝ) - -1) * (k : ℝ) - 1)) := p551_summ _ (by norm_num)
  have h1 := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => -p551_a n) atTop (nhds 0) := by
    have := p551_a_tendsto.neg
    rwa [neg_zero] at this
  have h3 : ∑' k : ℕ, p551_a k / (((1 : ℝ) - -1) * (k : ℝ) - 1) = 0 :=
    tendsto_nhds_unique (h1.congr (fun n => p551_psum_two n)) h2
  rw [h3, mul_zero]

theorem p551_psum_third (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), p551_a k / (((1 : ℝ) - 1 / 3) * (k : ℝ) - 1)
      = -p551_a n * (6 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, p551_a_zero]
    norm_num
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (2 * (n : ℤ) - 1) ≠ 0 := by omega
      exact_mod_cast this
    have e : ((1 : ℝ) - 1 / 3) * ((n + 1 : ℕ) : ℝ) - 1 = (2 * (n : ℝ) - 1) / 3 := by
      push_cast
      ring
    have e2 : (2 * ((n + 1 : ℕ) : ℝ) - 1) = 2 * (n : ℝ) + 1 := by
      push_cast
      ring
    have e3 : (6 * ((n + 1 : ℕ) : ℝ) - 1) = 6 * (n : ℝ) + 5 := by
      push_cast
      ring
    have h3' : (2 * (n : ℝ) - 1) / 3 ≠ 0 := div_ne_zero h3 (by norm_num)
    rw [Finset.sum_range_succ, ih, e, e2, e3, p551_a_succ, div_add_div _ _ h3 h3',
      div_eq_div_iff (mul_ne_zero h3 h3') h1]
    field_simp
    ring

theorem p551_const_third (b : ℝ) : constantTerm b (1 / 3) = 0 := by
  rw [p551_const_eq]
  have hs : Summable (fun k : ℕ => p551_a k / (((1 : ℝ) - 1 / 3) * (k : ℝ) - 1)) := p551_summ _ (by norm_num)
  have h1 := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => -p551_a n * (6 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1)) atTop (nhds 0) := by
    have h5 : Tendsto (fun n : ℕ => 5 * p551_a n) atTop (nhds 0) := by
      have := p551_a_tendsto.const_mul 5
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha := p551_a_pos n
    have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hd,
      abs_of_pos (by linarith : (0 : ℝ) < 6 * (n : ℝ) - 1), div_le_iff₀ hd]
    nlinarith
  have h3 : ∑' k : ℕ, p551_a k / (((1 : ℝ) - 1 / 3) * (k : ℝ) - 1) = 0 :=
    tendsto_nhds_unique (h1.congr (fun n => p551_psum_third n)) h2
  rw [h3, mul_zero]

noncomputable def p551_G (s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if s * (k : ℝ) = 1 then Real.log x else (x ^ (1 - s * (k : ℝ)) - 1) / (1 - s * (k : ℝ))

theorem p551_alg (a X d : ℝ) (hd : d ≠ 0) : a * ((X - 1) / (-d)) - a / d = -(a / d) * X := by
  field_simp
  ring

theorem p551_alg2 (a X d : ℝ) (hd : d ≠ 0) : a * ((X - 1) / (-d)) - a / d = a * X / (-d) := by
  field_simp
  ring

theorem p551_term (s : ℝ) (k : ℕ) (x : ℝ) :
    p551_a k * p551_G s k x - p551_a k / (s * (k : ℝ) - 1)
      = if s * (k : ℝ) = 1 then p551_a k * Real.log x
        else p551_a k * x ^ (1 - s * (k : ℝ)) / (1 - s * (k : ℝ)) := by
  by_cases h : s * (k : ℝ) = 1
  · rw [p551_G, if_pos h, if_pos h, h, sub_self, div_zero, sub_zero]
  · have hd : s * (k : ℝ) - 1 ≠ 0 := sub_ne_zero.2 h
    have h1 := p551_alg2 (p551_a k) (x ^ (1 - s * (k : ℝ))) (s * (k : ℝ) - 1) hd
    rw [neg_sub] at h1
    rw [p551_G, if_neg h, if_neg h]
    exact h1

theorem p551_tail_term (s : ℝ) (j : ℕ) (x : ℝ) (hj : 1 < s * (j : ℝ)) :
    p551_a j * p551_G s j x - p551_a j / (s * (j : ℝ) - 1)
      = -(p551_a j / (s * (j : ℝ) - 1)) * x ^ (1 - s * (j : ℝ)) := by
  have hd : s * (j : ℝ) - 1 ≠ 0 := by linarith
  have h1 := p551_alg (p551_a j) (x ^ (1 - s * (j : ℝ))) (s * (j : ℝ) - 1) hd
  rw [neg_sub] at h1
  rw [p551_G, if_neg (ne_of_gt hj)]
  exact h1

theorem p551_tail (s : ℝ) (hs : 0 < s) (K : ℕ) (hK : 1 < s * (K : ℝ)) (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun k : ℕ => p551_a (k + K) * p551_G s (k + K) x) ∧
    |∑' k : ℕ, p551_a (k + K) * p551_G s (k + K) x - ∑' k : ℕ, p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)|
      ≤ (∑' k : ℕ, p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)) * x ^ (1 - s * (K : ℝ)) := by
  have hc : Summable (fun k : ℕ => p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)) :=
    (summable_nat_add_iff K).2 (p551_summ s hs)
  have hj : ∀ k : ℕ, s * (K : ℝ) ≤ s * ((k + K : ℕ) : ℝ) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Nat.cast_add]
    nlinarith
  have hx0 : 0 < x := by linarith
  have hb : ∀ k : ℕ, ‖p551_a (k + K) * p551_G s (k + K) x - p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)‖
      ≤ p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1) * x ^ (1 - s * (K : ℝ)) := by
    intro k
    have h1 : 1 < s * ((k + K : ℕ) : ℝ) := lt_of_lt_of_le hK (hj k)
    have hcp : 0 < p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1) := div_pos (p551_a_pos _) (by linarith)
    have hp : 0 < x ^ (1 - s * ((k + K : ℕ) : ℝ)) := Real.rpow_pos_of_pos hx0 _
    rw [p551_tail_term s (k + K) x h1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hcp, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith [hj k])) hcp.le
  have hd : Summable (fun k : ℕ => p551_a (k + K) * p551_G s (k + K) x
      - p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)) :=
    Summable.of_norm_bounded (hc.mul_right _) hb
  have hAG : Summable (fun k : ℕ => p551_a (k + K) * p551_G s (k + K) x) :=
    (hd.add hc).congr (fun k => sub_add_cancel _ _)
  refine ⟨hAG, ?_⟩
  rw [← hAG.tsum_sub hc, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, (p551_a (k + K) * p551_G s (k + K) x - p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1))‖
      ≤ ∑' k : ℕ, ‖p551_a (k + K) * p551_G s (k + K) x - p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)‖ :=
        norm_tsum_le_tsum_norm hd.norm
    _ ≤ ∑' k : ℕ, p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1) * x ^ (1 - s * (K : ℝ)) :=
        Summable.tsum_le_tsum hb hd.norm (hc.mul_right _)
    _ = (∑' k : ℕ, p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)) * x ^ (1 - s * (K : ℝ)) := tsum_mul_right

theorem p551_expand (s : ℝ) (hs : 0 < s) (K : ℕ) (hK : 1 < s * (K : ℝ)) (x : ℝ) (hx : 1 ≤ x) :
    |∑' k : ℕ, p551_a k * p551_G s k x - ∑' k : ℕ, p551_a k / (s * (k : ℝ) - 1)
        - ∑ k ∈ Finset.range K, (p551_a k * p551_G s k x - p551_a k / (s * (k : ℝ) - 1))|
      ≤ (∑' k : ℕ, p551_a (k + K) / (s * ((k + K : ℕ) : ℝ) - 1)) * x ^ (1 - s * (K : ℝ)) := by
  obtain ⟨hAG, hbd⟩ := p551_tail s hs K hK x hx
  have hfull : Summable (fun k : ℕ => p551_a k * p551_G s k x) :=
    (summable_nat_add_iff (f := fun k : ℕ => p551_a k * p551_G s k x) K).1 hAG
  have e1 := hfull.sum_add_tsum_nat_add K
  have e2 := (p551_summ s hs).sum_add_tsum_nat_add K
  rw [← e1, ← e2, Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) hbd
  congr 1
  ring

theorem p551_a_one : p551_a 1 = 1 / 2 :=
  (p551_a_succ 0).trans (by rw [p551_a_zero]; norm_num)

theorem p551_a_two : p551_a 2 = 3 / 8 :=
  (p551_a_succ 1).trans (by rw [p551_a_one]; norm_num)

theorem p551_rpow_o_one (a : ℝ) (h : a < 0) :
    (fun y : ℝ => y ^ a) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
  (p551_rpow_o a 0 h).congr_right (fun y => Real.rpow_zero y)

theorem p551_div_rpow_O (b e : ℝ) (hb : 0 < b) :
    (fun r : ℝ => (r / b) ^ e) =O[atTop] (fun r : ℝ => r ^ e) := by
  refine ((Asymptotics.isBigO_refl (fun r : ℝ => r ^ e) atTop).const_mul_left ((b ^ e)⁻¹)).congr' ?_
    Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Real.div_rpow hr hb.le, div_eq_inv_mul]

theorem p551_core (b q : ℝ) (hb : 0 < b) (hq : q < 1)
    (hS : ∀ r : ℝ, b < r → rho b q r = b * ∑' k : ℕ, p551_a k * p551_G (1 - q) k (r / b))
    (K : ℕ) (hK : 1 < (1 - q) * (K : ℝ)) :
    (fun r : ℝ => rho b q r - constantTerm b q
        - b * ∑ k ∈ Finset.range K,
            (p551_a k * p551_G (1 - q) k (r / b) - p551_a k / ((1 - q) * (k : ℝ) - 1)))
      =O[atTop] (fun r : ℝ => r ^ (1 - (1 - q) * (K : ℝ))) := by
  have hs : 0 < 1 - q := by linarith
  have h1 : (fun r : ℝ => rho b q r - constantTerm b q
        - b * ∑ k ∈ Finset.range K,
            (p551_a k * p551_G (1 - q) k (r / b) - p551_a k / ((1 - q) * (k : ℝ) - 1)))
      =O[atTop] (fun r : ℝ => (r / b) ^ (1 - (1 - q) * (K : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound
      (b * ∑' k : ℕ, p551_a (k + K) / ((1 - q) * ((k + K : ℕ) : ℝ) - 1)) ?_
    filter_upwards [eventually_gt_atTop b] with r hr
    have hx : 1 ≤ r / b := by
      rw [le_div_iff₀ hb]
      linarith
    have h2 := p551_expand (1 - q) hs K hK (r / b) hx
    rw [hS r hr, p551_const_eq, ← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hb,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (div_pos (by linarith) hb) _), mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hb.le
  exact h1.trans (p551_div_rpow_O b _ hb)

theorem p551_t0 (s x : ℝ) :
    p551_a 0 * p551_G s 0 x - p551_a 0 / (s * ((0 : ℕ) : ℝ) - 1) = x := by
  rw [p551_term, Nat.cast_zero, mul_zero, if_neg zero_ne_one, sub_zero, Real.rpow_one, div_one,
    p551_a_zero, one_mul]

theorem p551_t1 (b q r : ℝ) (hb : 0 < b) (hr : 0 < r) :
    b * (p551_a 1 * p551_G (1 - q) 1 (r / b) - p551_a 1 / ((1 - q) * ((1 : ℕ) : ℝ) - 1))
      = if q = 0 then b / 2 * Real.log (r / b) else firstPowerTerm b q r := by
  rw [p551_term, Nat.cast_one, mul_one, p551_a_one]
  by_cases h : q = 0
  · have h' : (1 : ℝ) - q = 1 := by rw [h, sub_zero]
    rw [if_pos h', if_pos h]
    ring
  · have h' : ¬ ((1 : ℝ) - q = 1) := fun e => h (by linarith)
    have key : ∀ t : ℝ, t ≠ 0 → b * (1 / 2 * (r ^ t / b ^ t) / t) = b / b ^ t / (2 * t) * r ^ t := by
      intro t ht
      have hbt := (Real.rpow_pos_of_pos hb t).ne'
      field_simp
    rw [if_neg h', if_neg h, show (1 - (1 - q)) = q by ring, Real.div_rpow hr.le hb.le, firstPowerTerm,
      Real.rpow_sub hb, Real.rpow_one]
    exact key q h

theorem p551_t2 (b q r W p : ℝ) (hb : 0 < b) (hr : 0 < r) (hp : 2 * q - 1 = p) (hW : b ^ (2 * (1 - q)) = W) :
    b * (p551_a 2 * p551_G (1 - q) 2 (r / b) - p551_a 2 / ((1 - q) * ((2 : ℕ) : ℝ) - 1))
      = if q = 1 / 2 then 3 * b / 8 * Real.log (r / b) else 3 * W / (8 * p) * r ^ p := by
  subst hp
  subst hW
  rw [p551_term, Nat.cast_ofNat, p551_a_two]
  by_cases h : q = 1 / 2
  · have h' : (1 - q) * 2 = 1 := by rw [h]; norm_num
    rw [if_pos h', if_pos h]
    ring
  · have h' : ¬ ((1 - q) * 2 = 1) := fun e => h (by linarith)
    have hne : 2 * q - 1 ≠ 0 := fun e => h (by linarith)
    have key : ∀ t : ℝ, t ≠ 0 → b * (3 / 8 * (r ^ t / b ^ t) / t) = 3 * (b / b ^ t) / (8 * t) * r ^ t := by
      intro t ht
      have hbt := (Real.rpow_pos_of_pos hb t).ne'
      field_simp
    have e2 : b ^ (2 * (1 - q)) = b / b ^ (2 * q - 1) := by
      rw [show 2 * (1 - q) = 1 - (2 * q - 1) by ring, Real.rpow_sub hb, Real.rpow_one]
    rw [if_neg h', if_neg h, show (1 - (1 - q) * 2) = 2 * q - 1 by ring, Real.div_rpow hr.le hb.le, e2]
    exact key _ hne

theorem p551_sum3 (b q r W p : ℝ) (hb : 0 < b) (hr : 0 < r) (hp : 2 * q - 1 = p)
    (hW : b ^ (2 * (1 - q)) = W) :
    b * ∑ k ∈ Finset.range 3,
        (p551_a k * p551_G (1 - q) k (r / b) - p551_a k / ((1 - q) * (k : ℝ) - 1))
      = r + (if q = 0 then b / 2 * Real.log (r / b) else firstPowerTerm b q r)
          + (if q = 1 / 2 then 3 * b / 8 * Real.log (r / b) else 3 * W / (8 * p) * r ^ p) := by
  have e0 : b * (r / b) = r := by
    field_simp
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, mul_add, mul_add, p551_t0,
    p551_t1 b q r hb hr, p551_t2 b q r W p hb hr hp hW, e0]

theorem p551_three (b q W p e : ℝ) (hb : 0 < b) (hq : q < 2 / 3) (hp : 2 * q - 1 = p) (he : 3 * q - 2 = e)
    (hW : b ^ (2 * (1 - q)) = W)
    (hS : ∀ r : ℝ, b < r → rho b q r = b * ∑' k : ℕ, p551_a k * p551_G (1 - q) k (r / b)) :
    (fun r : ℝ => rho b q r - constantTerm b q - r
        - (if q = 0 then b / 2 * Real.log (r / b) else firstPowerTerm b q r)
        - (if q = 1 / 2 then 3 * b / 8 * Real.log (r / b) else 3 * W / (8 * p) * r ^ p))
      =O[atTop] (fun r : ℝ => r ^ e) := by
  have h := p551_core b q hb (by linarith) hS 3 (by push_cast; linarith)
  have e3 : (1 - (1 - q) * ((3 : ℕ) : ℝ)) = e := by
    rw [← he]
    push_cast
    ring
  rw [e3] at h
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop b] with r hr
  rw [p551_sum3 b q r W p hb (by linarith) hp hW]
  ring

theorem p551_fin_o (b q : ℝ) (hb : 0 < b) (hq12 : 1 / 2 < q) (hq1 : q < 1) (K : ℕ) :
    (fun r : ℝ => b * ∑ k ∈ Finset.range K,
        (p551_a (3 + k) * p551_G (1 - q) (3 + k) (r / b)
          - p551_a (3 + k) / ((1 - q) * ((3 + k : ℕ) : ℝ) - 1)))
      =o[atTop] (fun r : ℝ => r ^ (2 * q - 1)) := by
  refine (Asymptotics.IsLittleO.fun_sum (fun k _ => ?_)).const_mul_left b
  by_cases h : (1 - q) * ((3 + k : ℕ) : ℝ) = 1
  · simp only [p551_term, if_pos h]
    exact (p551_logb_o_rpow b (2 * q - 1) hb (by linarith)).const_mul_left _
  · simp only [p551_term, if_neg h]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlt : 1 - (1 - q) * ((3 + k : ℕ) : ℝ) < 2 * q - 1 := by
      push_cast
      nlinarith
    have h1 := ((p551_div_rpow_O b (1 - (1 - q) * ((3 + k : ℕ) : ℝ)) hb).trans_isLittleO
      (p551_rpow_o _ (2 * q - 1) hlt)).const_mul_left
        (p551_a (3 + k) / (1 - (1 - q) * ((3 + k : ℕ) : ℝ)))
    exact h1.congr_left (fun r => by ring)

theorem p551_forward_of_series (b q : ℝ) (hb : 0 < b) (hq1 : q < 1)
    (hS : ∀ r : ℝ, b < r → rho b q r = b * ∑' k : ℕ, p551_a k * p551_G (1 - q) k (r / b)) :
    (q < 0 → q ≠ -1 →
      (fun r : ℝ => rho b q r - (r + constantTerm b q + firstPowerTerm b q r))
        =O[atTop] (fun r : ℝ => r ^ (2 * q - 1))) ∧
    (q = -1 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r - (b ^ 4 / 8) * r ^ (-3 : ℝ)))
        =o[atTop] (fun r : ℝ => r ^ (-3 : ℝ))) ∧
    (q = 0 →
      (fun r : ℝ => rho b q r - (r + b / 2 * Real.log (r / b) + constantTerm b q))
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    (0 < q → q < 1 / 2 → q ≠ 1 / 3 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r + constantTerm b q))
        =o[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    (q = 1 / 3 →
      (fun r : ℝ => rho b q r -
        (r + firstPowerTerm b q r - (9 * b ^ (4 / 3 : ℝ) / 8) * r ^ (-1 / 3 : ℝ)))
        =o[atTop] (fun r : ℝ => r ^ (-1 / 3 : ℝ))) ∧
    (q = 1 / 2 →
      (fun r : ℝ => rho b q r - (r + firstPowerTerm b q r + (3 * b / 8) * Real.log (r / b)))
        =o[atTop] (fun r : ℝ => Real.log (r / b))) ∧
    (1 / 2 < q →
      (fun r : ℝ => rho b q r -
        (r + firstPowerTerm b q r + (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))) *
          r ^ (2 * q - 1)))
        =o[atTop] (fun r : ℝ => r ^ (2 * q - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq hne
    have h0 : ¬ (q = 0) := by linarith
    have h12 : ¬ (q = 1 / 2) := by linarith
    have h3 := p551_three b q (b ^ (2 * (1 - q))) (2 * q - 1) (3 * q - 2) hb (by linarith) rfl rfl rfl hS
    have h4 := (h3.trans (p551_rpow_o (3 * q - 2) (2 * q - 1) (by linarith)).isBigO).add
      ((Asymptotics.isBigO_refl (fun r : ℝ => r ^ (2 * q - 1)) atTop).const_mul_left
        (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))))
    refine h4.congr_left (fun r => ?_)
    simp only [if_neg h0, if_neg h12]
    ring
  · intro hq
    subst hq
    have h0 : ¬ ((-1 : ℝ) = 0) := by norm_num
    have h12 : ¬ ((-1 : ℝ) = 1 / 2) := by norm_num
    have hW : b ^ (2 * ((1 : ℝ) - -1)) = b ^ 4 := by
      rw [show (2 * ((1 : ℝ) - -1)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 := p551_three b (-1) (b ^ 4) (-3) (-5) hb (by norm_num) (by norm_num) (by norm_num) hW hS
    refine (h3.trans_isLittleO (p551_rpow_o (-5) (-3) (by norm_num))).congr_left (fun r => ?_)
    simp only [if_neg h0, if_neg h12, p551_const_m1]
    ring
  · intro hq
    subst hq
    have h12 : ¬ ((0 : ℝ) = 1 / 2) := by norm_num
    have h3 := p551_three b 0 (b ^ (2 * ((1 : ℝ) - 0))) (-1) (-2) hb (by norm_num) (by norm_num) (by norm_num)
      rfl hS
    have h4 := (h3.trans_isLittleO (p551_rpow_o_one (-2) (by norm_num))).add
      ((p551_rpow_o_one (-1) (by norm_num)).const_mul_left (3 * b ^ (2 * ((1 : ℝ) - 0)) / (8 * -1)))
    refine h4.congr_left (fun r => ?_)
    simp only [if_true, if_neg h12]
    ring
  · intro hq0 hq12 hne
    have h0 : ¬ (q = 0) := by linarith
    have h12 : ¬ (q = 1 / 2) := by linarith
    have h3 := p551_three b q (b ^ (2 * (1 - q))) (2 * q - 1) (3 * q - 2) hb (by linarith) rfl rfl rfl hS
    have h4 := (h3.trans_isLittleO (p551_rpow_o_one (3 * q - 2) (by linarith))).add
      ((p551_rpow_o_one (2 * q - 1) (by linarith)).const_mul_left
        (3 * b ^ (2 * (1 - q)) / (8 * (2 * q - 1))))
    refine h4.congr_left (fun r => ?_)
    simp only [if_neg h0, if_neg h12]
    ring
  · intro hq
    subst hq
    have h0 : ¬ ((1 / 3 : ℝ) = 0) := by norm_num
    have h12 : ¬ ((1 / 3 : ℝ) = 1 / 2) := by norm_num
    have hW : b ^ (2 * ((1 : ℝ) - 1 / 3)) = b ^ (4 / 3 : ℝ) := by
      congr 1
      norm_num
    have h3 := p551_three b (1 / 3) (b ^ (4 / 3 : ℝ)) (-1 / 3) (-1) hb (by norm_num) (by norm_num)
      (by norm_num) hW hS
    refine (h3.trans_isLittleO (p551_rpow_o (-1) (-1 / 3) (by norm_num))).congr_left (fun r => ?_)
    simp only [if_neg h0, if_neg h12, p551_const_third]
    ring
  · intro hq
    subst hq
    have h0 : ¬ ((1 / 2 : ℝ) = 0) := by norm_num
    have h3 := p551_three b (1 / 2) (b ^ (2 * ((1 : ℝ) - 1 / 2))) 0 (-1 / 2) hb (by norm_num) (by norm_num)
      (by norm_num) rfl hS
    have h4 := ((h3.trans_isLittleO (p551_rpow_o_one (-1 / 2) (by norm_num))).trans
      (p551_one_o_logb b 1 hb)).add (p551_one_o_logb b (constantTerm b (1 / 2)) hb)
    refine h4.congr_left (fun r => ?_)
    simp only [if_neg h0, if_true]
    ring
  · intro hq12
    have h0 : ¬ (q = 0) := by linarith
    have h12 : ¬ (q = 1 / 2) := by linarith
    have hs : 0 < 1 - q := by linarith
    have hK1 : 1 ≤ (1 - q) * ((Nat.ceil (1 / (1 - q)) : ℕ) : ℝ) := by
      have := (div_le_iff₀ hs).1 (Nat.le_ceil (1 / (1 - q)))
      linarith
    have hK : 1 < (1 - q) * ((3 + Nat.ceil (1 / (1 - q)) : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hc := p551_core b q hb hq1 hS (3 + Nat.ceil (1 / (1 - q))) hK
    have hlt : 1 - (1 - q) * ((3 + Nat.ceil (1 / (1 - q)) : ℕ) : ℝ) < 2 * q - 1 := by
      push_cast
      nlinarith
    have h4 := ((hc.trans_isLittleO (p551_rpow_o _ (2 * q - 1) hlt)).add
      (p551_const_o_rpow (constantTerm b q) (2 * q - 1) (by linarith))).add
      (p551_fin_o b q hb hq12 hq1 (Nat.ceil (1 / (1 - q))))
    refine h4.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop b] with r hr
    rw [Finset.sum_range_add, mul_add, p551_sum3 b q r (b ^ (2 * (1 - q))) (2 * q - 1) hb (by linarith) rfl rfl,
      if_neg h0, if_neg h12]
    ring

theorem p551_choose_eq (a : ℝ) (n : ℕ) :
    Ring.choose (a + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, Ring.multichoose_eq] at h1
  have hn : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [eq_div_iff hn, mul_comm]
  exact h1

theorem p551_binom (a x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) * x ^ n) (1 / (1 - x) ^ a) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hx
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hmem
  rw [zero_add] at h
  refine h.congr_fun ?_
  intro n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, p551_choose_eq, smul_eq_mul]

theorem p551_binom_half (z : ℝ) (hz : |z| < 1) :
    HasSum (fun k : ℕ => p551_a k * z ^ k) (1 / (1 - z) ^ (1 / 2 : ℝ)) :=
  p551_binom (1 / 2) z hz

theorem p551_G_summable (s : ℝ) (hs : 0 < s) (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun k : ℕ => p551_a k * p551_G s k x) := by
  have hK : 1 < s * ((Nat.ceil (1 / s) + 1 : ℕ) : ℝ) := by
    have := (div_le_iff₀ hs).1 (Nat.le_ceil (1 / s))
    push_cast
    nlinarith
  exact (summable_nat_add_iff (f := fun k : ℕ => p551_a k * p551_G s k x) _).1 (p551_tail s hs _ hK x hx).1

theorem p551_G_deriv (s : ℝ) (k : ℕ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => p551_a k * p551_G s k x) (p551_a k * y ^ (-(s * (k : ℝ)))) y := by
  have key : HasDerivAt (p551_G s k) (y ^ (-(s * (k : ℝ)))) y := by
    by_cases h : s * (k : ℝ) = 1
    · have h1 : p551_G s k = Real.log := by
        funext x
        rw [p551_G, if_pos h]
      rw [h1, h, Real.rpow_neg_one]
      exact Real.hasDerivAt_log hy.ne'
    · have h1 : p551_G s k = fun x : ℝ => (x ^ (1 - s * (k : ℝ)) - 1) / (1 - s * (k : ℝ)) := by
        funext x
        rw [p551_G, if_neg h]
      have hd : 1 - s * (k : ℝ) ≠ 0 := fun e => h (by linarith)
      have h2 := ((Real.hasDerivAt_rpow_const (x := y) (p := 1 - s * (k : ℝ)) (Or.inl hy.ne')).sub_const
        1).div_const (1 - s * (k : ℝ))
      rw [h1]
      refine h2.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hd]
      congr 1
      ring
  exact key.const_mul (p551_a k)

theorem p551_rpow_neg_mul (s y : ℝ) (k : ℕ) (hy : 0 < y) : y ^ (-(s * (k : ℝ))) = (y ^ (-s)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, neg_mul]

theorem p551_Rs_deriv (s : ℝ) (hs : 0 < s) (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => ∑' k : ℕ, p551_a k * p551_G s k y) (1 / (1 - x ^ (-s)) ^ (1 / 2 : ℝ)) x := by
  obtain ⟨x0, h1, h2⟩ : ∃ x0 : ℝ, 1 < x0 ∧ x0 < x := ⟨(1 + x) / 2, by linarith, by linarith⟩
  have hx00 : 0 < x0 := by linarith
  have hz0 : 0 < x0 ^ (-s) := Real.rpow_pos_of_pos hx00 _
  have hz1 : x0 ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hu : Summable (fun k : ℕ => p551_a k * (x0 ^ (-s)) ^ k) :=
    (p551_binom_half _ (by rw [abs_of_pos hz0]; exact hz1)).summable
  have hb : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioi x0 →
      ‖p551_a k * y ^ (-(s * (k : ℝ)))‖ ≤ p551_a k * (x0 ^ (-s)) ^ k := by
    intro k y hy
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.1 hy]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (p551_a_pos k) (Real.rpow_pos_of_pos hy0 _)),
      ← p551_rpow_neg_mul s x0 k hx00]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx00 (le_of_lt (Set.mem_Ioi.1 hy))
      (neg_nonpos.2 (mul_nonneg hs.le (Nat.cast_nonneg k)))) (p551_a_pos k).le
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (fun k y hy => p551_G_deriv s k y (by linarith [Set.mem_Ioi.1 hy])) hb (Set.mem_Ioi.2 h2)
    (p551_G_summable s hs x hx.le) (Set.mem_Ioi.2 h2)
  have hx0 : 0 < x := by linarith
  have hxz0 : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx0 _
  have hxz1 : x ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  have hsum := (p551_binom_half (x ^ (-s)) (by rw [abs_of_pos hxz0]; exact hxz1)).tsum_eq
  refine key.congr_deriv ?_
  rw [← hsum]
  exact tsum_congr (fun k => by rw [p551_rpow_neg_mul s x k hx0])

noncomputable def p551_u (β : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval β / (n.factorial : ℝ)

theorem p551_u_nonneg (β : ℝ) (hβ : 0 < β) (n : ℕ) : 0 ≤ p551_u β n :=
  div_nonneg (ascPochhammer_pos n β hβ).le (Nat.cast_nonneg _)

theorem p551_L_term_bound (s β w : ℝ) (hs : 0 < s) (hβ : 0 < β) (hw0 : 0 < w) (n : ℕ) :
    ‖2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * w ^ ((n : ℝ) + 1 / 2)‖
      ≤ (2 / s * w ^ (1 / 2 : ℝ)) * (p551_u β n * w ^ n) := by
  have hu := p551_u_nonneg β hβ n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hWn : 0 ≤ w ^ n := pow_nonneg hw0.le n
  have hWh : 0 ≤ w ^ (1 / 2 : ℝ) := Real.rpow_nonneg hw0.le _
  have hdiv : p551_u β n / (2 * (n : ℝ) + 1) ≤ p551_u β n := div_le_self hu (by linarith)
  have hd0 : 0 ≤ p551_u β n / (2 * (n : ℝ) + 1) := div_nonneg hu (by linarith)
  have h2s : 0 ≤ 2 / s := by positivity
  rw [Real.rpow_add hw0, Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg h2s hd0) (mul_nonneg hWn hWh))]
  have h1 : p551_u β n / (2 * (n : ℝ) + 1) * (w ^ n * w ^ (1 / 2 : ℝ)) ≤ p551_u β n * (w ^ n * w ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hdiv (mul_nonneg hWn hWh)
  have h2 := mul_le_mul_of_nonneg_left h1 h2s
  refine le_trans (le_of_eq ?_) (le_trans h2 (le_of_eq ?_))
  · ring
  · ring

theorem p551_L_deriv (s β : ℝ) (hs : 0 < s) (hβ : 0 < β) (hsβ : s * β = s + 1) (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => ∑' n : ℕ, 2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - y ^ (-s)) ^ ((n : ℝ) + 1 / 2))
      (1 / (1 - x ^ (-s)) ^ (1 / 2 : ℝ)) x := by
  obtain ⟨x0, h1, h2⟩ : ∃ x0 : ℝ, 1 < x0 ∧ x0 < x := ⟨(1 + x) / 2, by linarith, by linarith⟩
  have hx00 : 0 < x0 := by linarith
  have hx0 : 0 < x := by linarith
  have hwpos : ∀ y : ℝ, 1 < y → 0 < 1 - y ^ (-s) := by
    intro y hy
    have := Real.rpow_lt_one_of_one_lt_of_neg hy (by linarith : -s < 0)
    linarith
  have hw0 : 0 < 1 - x0 ^ (-s) := hwpos x0 h1
  have hw1pos : 0 < 1 - (x + 1) ^ (-s) := hwpos (x + 1) (by linarith)
  have hw1lt : 1 - (x + 1) ^ (-s) < 1 := by
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x + 1) (-s)
    linarith
  have hU : Summable (fun n : ℕ => p551_u β n * (1 - (x + 1) ^ (-s)) ^ n * ((1 - x0 ^ (-s)) ^ (-(1 / 2 : ℝ)) * 1)) :=
    (p551_binom β _ (by rw [abs_of_pos hw1pos]; exact hw1lt)).summable.mul_right _
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo x0 (x + 1) →
      HasDerivAt (fun y : ℝ => 2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - y ^ (-s)) ^ ((n : ℝ) + 1 / 2))
        (p551_u β n * (1 - y ^ (-s)) ^ n * ((1 - y ^ (-s)) ^ (-(1 / 2 : ℝ)) * y ^ (-s - 1))) y := by
    intro n y hy
    have hy1 : 1 < y := lt_trans h1 hy.1
    have hy0 : 0 < y := by linarith
    have hw := hwpos y hy1
    have hwd : HasDerivAt (fun y : ℝ => 1 - y ^ (-s)) (s * y ^ (-s - 1)) y :=
      ((Real.hasDerivAt_rpow_const (x := y) (p := -s) (Or.inl hy0.ne')).const_sub 1).congr_deriv (by ring)
    have hpw := (hwd.rpow_const (p := (n : ℝ) + 1 / 2) (Or.inl hw.ne')).const_mul
      (2 / s * (p551_u β n / (2 * (n : ℝ) + 1)))
    refine hpw.congr_deriv ?_
    have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) + -(1 / 2) by ring, Real.rpow_add hw, Real.rpow_natCast]
    field_simp
  have hb : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo x0 (x + 1) →
      ‖p551_u β n * (1 - y ^ (-s)) ^ n * ((1 - y ^ (-s)) ^ (-(1 / 2 : ℝ)) * y ^ (-s - 1))‖
        ≤ p551_u β n * (1 - (x + 1) ^ (-s)) ^ n * ((1 - x0 ^ (-s)) ^ (-(1 / 2 : ℝ)) * 1) := by
    intro n y hy
    have hy1 : 1 < y := lt_trans h1 hy.1
    have hy0 : 0 < y := by linarith
    have hw := hwpos y hy1
    have hu := p551_u_nonneg β hβ n
    have hle1 : 1 - y ^ (-s) ≤ 1 - (x + 1) ^ (-s) := by
      have := Real.rpow_le_rpow_of_nonpos hy0 hy.2.le (by linarith : -s ≤ 0)
      linarith
    have hle0 : 1 - x0 ^ (-s) ≤ 1 - y ^ (-s) := by
      have := Real.rpow_le_rpow_of_nonpos hx00 hy.1.le (by linarith : -s ≤ 0)
      linarith
    have hWn : (1 - y ^ (-s)) ^ n ≤ (1 - (x + 1) ^ (-s)) ^ n := pow_le_pow_left₀ hw.le hle1 n
    have hWh : (1 - y ^ (-s)) ^ (-(1 / 2 : ℝ)) ≤ (1 - x0 ^ (-s)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hw0 hle0 (by norm_num)
    have hY : y ^ (-s - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
    have hWh0 : 0 ≤ (1 - y ^ (-s)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hw.le _
    have hY0 : 0 ≤ y ^ (-s - 1) := Real.rpow_nonneg hy0.le _
    have hWn0 : 0 ≤ (1 - y ^ (-s)) ^ n := pow_nonneg hw.le n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hu hWn0) (mul_nonneg hWh0 hY0))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hWn hu)
      (mul_le_mul hWh hY hY0 (Real.rpow_nonneg hw0.le _)) (mul_nonneg hWh0 hY0)
      (mul_nonneg hu (pow_nonneg hw1pos.le n))
  have hwx := hwpos x hx
  have hwx1 : 1 - x ^ (-s) < 1 := by
    have := Real.rpow_pos_of_pos hx0 (-s)
    linarith
  have hbin := p551_binom β (1 - x ^ (-s)) (by rw [abs_of_pos hwx]; exact hwx1)
  have hg0 : Summable (fun n : ℕ => 2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - x ^ (-s)) ^ ((n : ℝ) + 1 / 2)) :=
    Summable.of_norm_bounded (hbin.summable.mul_left (2 / s * (1 - x ^ (-s)) ^ (1 / 2 : ℝ)))
      (fun n => p551_L_term_bound s β _ hs hβ hwx n)
  have hmem : x ∈ Set.Ioo x0 (x + 1) := ⟨h2, by linarith⟩
  have key := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo hg hb hmem hg0 hmem
  refine key.congr_deriv ?_
  have hsum : ∑' n : ℕ, p551_u β n * (1 - x ^ (-s)) ^ n = 1 / (1 - (1 - x ^ (-s))) ^ β := hbin.tsum_eq
  have hX := (Real.rpow_pos_of_pos hx0 (-(s + 1))).ne'
  have hWh := (Real.rpow_pos_of_pos hwx (1 / 2 : ℝ)).ne'
  rw [tsum_mul_right, hsum, sub_sub_cancel, ← Real.rpow_mul hx0.le, neg_mul, hsβ,
    show -s - 1 = -(s + 1) by ring, Real.rpow_neg hwx.le]
  field_simp

theorem p551_poch32 (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2) = (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2) := by
  induction n with
  | zero => simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.cast_zero, mul_zero, zero_add, mul_one]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

theorem p551_coef (β : ℝ) (n : ℕ) :
    ((n.factorial : ℕ) : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval β
      * ((ascPochhammer ℝ n).eval (3 / 2))⁻¹ = p551_u β n / (2 * (n : ℝ) + 1) := by
  have hP := (ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)).ne'
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [p551_poch32, p551_u]
  field_simp

theorem p551_rho_eq (b q r : ℝ) (hb : 0 < b) (hq : q < 1) (hr : b < r) :
    rho b q r = b * ∑' n : ℕ, 2 / (1 - q) * (p551_u (1 - 1 / (q - 1)) n / (2 * (n : ℝ) + 1))
      * (1 - (r / b) ^ (-(1 - q))) ^ ((n : ℝ) + 1 / 2) := by
  have hr0 : 0 < r := by linarith
  have hx : 1 < r / b := by
    rw [lt_div_iff₀ hb]
    linarith
  have hz : (b / r) ^ (1 - q) = (r / b) ^ (-(1 - q)) := by
    rw [← inv_div r b, Real.inv_rpow (div_pos hr0 hb).le, ← Real.rpow_neg (div_pos hr0 hb).le]
  have hw : 0 < 1 - (r / b) ^ (-(1 - q)) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith : -(1 - q) < 0)
    linarith
  simp only [rho]
  rw [hz, ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [p551_coef, Real.rpow_add hw, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  ring

theorem p551_L_tendsto (s β : ℝ) (hs : 0 < s) (hβ : 0 < β) :
    Tendsto (fun y : ℝ => ∑' n : ℕ, 2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - y ^ (-s)) ^ ((n : ℝ) + 1 / 2))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hB : Tendsto (fun y : ℝ => 2 / s * (1 - y ^ (-s)) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (s * β))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ (-s)) (nhds 1) (nhds 1) := by
      have := (Real.continuousAt_rpow_const 1 (-s) (Or.inl one_ne_zero)).tendsto
      rwa [Real.one_rpow] at this
    have h2 : Tendsto (fun y : ℝ => (1 - y ^ (-s)) ^ (1 / 2 : ℝ)) (nhds 1) (nhds 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
      rwa [sub_self, Real.zero_rpow (by norm_num)] at this
    have h3 := ((h2.const_mul (2 / s)).mul_const ((2 : ℝ) ^ (s * β))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa only [mul_zero, zero_mul] using h3
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hw : 0 < 1 - y ^ (-s) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hy.1 (by linarith : -s < 0)
    linarith
  have hw1 : 1 - y ^ (-s) < 1 := by
    have := Real.rpow_pos_of_pos hy0 (-s)
    linarith
  have hbin := p551_binom β (1 - y ^ (-s)) (by rw [abs_of_pos hw]; exact hw1)
  have hsum : ∑' n : ℕ, p551_u β n * (1 - y ^ (-s)) ^ n = 1 / (1 - (1 - y ^ (-s))) ^ β := hbin.tsum_eq
  have hsm : Summable (fun n : ℕ => (2 / s * (1 - y ^ (-s)) ^ (1 / 2 : ℝ)) * (p551_u β n * (1 - y ^ (-s)) ^ n)) :=
    hbin.summable.mul_left _
  have hbd := fun n : ℕ => p551_L_term_bound s β (1 - y ^ (-s)) hs hβ hw n
  have hn : Summable (fun n : ℕ =>
      ‖2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - y ^ (-s)) ^ ((n : ℝ) + 1 / 2)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbd hsm
  have hc0 : 0 ≤ 2 / s * (1 - y ^ (-s)) ^ (1 / 2 : ℝ) :=
    mul_nonneg (div_nonneg zero_le_two hs.le) (Real.rpow_nonneg hw.le _)
  calc ‖∑' n : ℕ, 2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - y ^ (-s)) ^ ((n : ℝ) + 1 / 2)‖
      ≤ ∑' n : ℕ, ‖2 / s * (p551_u β n / (2 * (n : ℝ) + 1)) * (1 - y ^ (-s)) ^ ((n : ℝ) + 1 / 2)‖ :=
        norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (2 / s * (1 - y ^ (-s)) ^ (1 / 2 : ℝ)) * (p551_u β n * (1 - y ^ (-s)) ^ n) :=
        Summable.tsum_le_tsum hbd hn hsm
    _ = 2 / s * (1 - y ^ (-s)) ^ (1 / 2 : ℝ) * (1 / (1 - (1 - y ^ (-s))) ^ β) := by
        rw [tsum_mul_left, hsum]
    _ ≤ 2 / s * (1 - y ^ (-s)) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (s * β) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        rw [sub_sub_cancel, ← Real.rpow_mul hy0.le, one_div, ← Real.rpow_neg hy0.le, neg_mul, neg_neg]
        exact Real.rpow_le_rpow hy0.le hy.2.le (mul_pos hs hβ).le

theorem p551_a_le_one (k : ℕ) : p551_a k ≤ 1 := by
  have h := p551_a_sq k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact le_of_not_gt fun hgt => by nlinarith [mul_nonneg (sq_nonneg (p551_a k)) hk]

theorem p551_Rs_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (fun y : ℝ => ∑' k : ℕ, p551_a k * p551_G s k y) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hsum : Summable (fun k : ℕ => |p551_a k / (s * (k : ℝ) - 1)| + 1 / (s * (k : ℝ)) ^ 2) := by
    refine (p551_summ s hs).abs.add ?_
    have h2 : Summable (fun k : ℕ => 1 / s ^ 2 * (1 / (k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
    exact h2.congr (fun k => by rw [mul_pow]; ring)
  have h0 : Tendsto (fun y : ℝ => ∑' k : ℕ, p551_a k * p551_G s k y) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
    · intro k
      have hc := (p551_G_deriv s k 1 one_pos).continuousAt.tendsto
      have hG1 : p551_a k * p551_G s k 1 = 0 := by
        rw [p551_G]
        split_ifs with h
        · rw [Real.log_one, mul_zero]
        · rw [Real.one_rpow, sub_self, zero_div, mul_zero]
      rw [hG1] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with y hy
      intro k
      have ha := p551_a_pos k
      have hy0 : 0 < y := by linarith [hy.1]
      by_cases h : s * (k : ℝ) = 1
      · have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy.1.le
        have hlog1 : Real.log y ≤ 1 := by
          have := Real.log_le_sub_one_of_pos hy0
          linarith [hy.2]
        have hb1 : 1 / (s * (k : ℝ)) ^ 2 = 1 := by
          rw [h]
          norm_num
        rw [p551_G, if_pos h, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hlog0), hb1]
        have h5 := mul_le_mul (p551_a_le_one k) hlog1 hlog0 zero_le_one
        exact le_trans (by linarith) (le_add_of_nonneg_left (abs_nonneg _))
      · have he : 1 - s * (k : ℝ) ≤ 1 := by linarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) k)]
        have hp0 : 0 < y ^ (1 - s * (k : ℝ)) := Real.rpow_pos_of_pos hy0 _
        have hp1 : y ^ (1 - s * (k : ℝ)) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le hy.1.le he
          rw [Real.rpow_one] at this
          linarith [hy.2]
        have habs : |y ^ (1 - s * (k : ℝ)) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have e1 : |p551_a k / (s * (k : ℝ) - 1)| = p551_a k * (1 / |1 - s * (k : ℝ)|) := by
          rw [abs_div, abs_of_pos ha, abs_sub_comm, mul_one_div]
        have h1 : |y ^ (1 - s * (k : ℝ)) - 1| / |1 - s * (k : ℝ)| ≤ 1 / |1 - s * (k : ℝ)| :=
          div_le_div_of_nonneg_right habs (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 ha.le
        have h3 : (0 : ℝ) ≤ 1 / (s * (k : ℝ)) ^ 2 := by positivity
        rw [p551_G, if_neg h, Real.norm_eq_abs, abs_mul, abs_of_pos ha, abs_div, e1]
        linarith
  rwa [tsum_zero] at h0

theorem p551_zero_of_deriv (D : ℝ → ℝ) (hD : ∀ y : ℝ, 1 < y → HasDerivAt D 0 y)
    (hlim : Tendsto D (nhdsWithin 1 (Set.Ioi 1)) (nhds 0)) (x : ℝ) (hx : 1 < x) : D x = 0 := by
  have hconst : ∀ y : ℝ, y ∈ Set.Ioo 1 x → D x = D y := by
    intro y hy
    exact constant_of_has_deriv_right_zero (f := D) (a := y) (b := x)
      (fun t ht => (hD t (lt_of_lt_of_le hy.1 ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (lt_of_lt_of_le hy.1 ht.1)).hasDerivWithinAt) x ⟨hy.2.le, le_refl _⟩
  have hev : (fun _ : ℝ => D x) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] D := by
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact hconst y hy
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim

theorem p551_series (b q : ℝ) (hb : 0 < b) (hq : q < 1) (r : ℝ) (hr : b < r) :
    rho b q r = b * ∑' k : ℕ, p551_a k * p551_G (1 - q) k (r / b) := by
  have hs : 0 < 1 - q := by linarith
  have hβe : 1 - 1 / (q - 1) = 1 + 1 / (1 - q) := by
    rw [show q - 1 = -(1 - q) by ring, div_neg]
    ring
  have hβ : 0 < 1 - 1 / (q - 1) := by
    rw [hβe]
    positivity
  have hsβ : (1 - q) * (1 - 1 / (q - 1)) = (1 - q) + 1 := by
    rw [hβe, mul_add, mul_one, mul_one_div_cancel hs.ne']
  have hx : 1 < r / b := by
    rw [lt_div_iff₀ hb]
    linarith
  have hD : ∀ y : ℝ, 1 < y → HasDerivAt (fun y : ℝ =>
      (∑' n : ℕ, 2 / (1 - q) * (p551_u (1 - 1 / (q - 1)) n / (2 * (n : ℝ) + 1))
        * (1 - y ^ (-(1 - q))) ^ ((n : ℝ) + 1 / 2)) - ∑' k : ℕ, p551_a k * p551_G (1 - q) k y) 0 y := by
    intro y hy
    exact (HasDerivAt.sub (p551_L_deriv (1 - q) _ hs hβ hsβ y hy) (p551_Rs_deriv (1 - q) hs y hy)).congr_deriv
      (sub_self _)
  have hlim := (p551_L_tendsto (1 - q) (1 - 1 / (q - 1)) hs hβ).sub (p551_Rs_tendsto (1 - q) hs)
  rw [sub_zero] at hlim
  have h0 := p551_zero_of_deriv _ hD hlim (r / b) hx
  rw [p551_rho_eq b q r hb hq hr]
  exact congrArg (fun t => b * t) (sub_eq_zero.1 h0)

end Mo321300Corrected

open OMA.S_mo_321300 Mo321300Corrected Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_321300.main := by
  refine ⟨fun b q hb hq => ?_, fun b q hb hq => ?_⟩
  · exact p551_forward_of_series b q hb hq (fun r hr => p551_series b q hb hq r hr)
  · exact p551_inv b q hb hq (p551_forward_of_series b q hb hq (fun r hr => p551_series b q hb hq r hr))
