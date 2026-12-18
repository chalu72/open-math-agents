import OMAStatements.S_mo_254585

import Mathlib

/-!
# MathOverflow 254585: the minimum Sobolev energy is continuous in the split point (smooth test functions)

A rescaling estimate for the residuals gives joint continuity of the one-sided infimum in the length and the datum.
-/

namespace MO254585Corrected
open OMA.S_mo_254585 Set MeasureTheory
open scoped unitInterval

-- Minkowski-type estimate for the Euclidean norm of a pair.
theorem p128_mink {u s d w : ℝ} (hu : 0 ≤ u) (_hs : 0 ≤ s) (hd : 0 ≤ d) (h : u ≤ s + d) :
    Real.sqrt (u ^ 2 + w ^ 2) ≤ Real.sqrt (s ^ 2 + w ^ 2) + d := by
  have hS0 : 0 ≤ Real.sqrt (s ^ 2 + w ^ 2) := Real.sqrt_nonneg _
  have hS2 : Real.sqrt (s ^ 2 + w ^ 2) ^ 2 = s ^ 2 + w ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsS : s ≤ Real.sqrt (s ^ 2 + w ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg w])
  have hu2 : u ^ 2 ≤ (s + d) ^ 2 := pow_le_pow_left₀ hu h 2
  have hsd : s * d ≤ Real.sqrt (s ^ 2 + w ^ 2) * d := mul_le_mul_of_nonneg_right hsS hd
  calc Real.sqrt (u ^ 2 + w ^ 2)
      ≤ Real.sqrt ((Real.sqrt (s ^ 2 + w ^ 2) + d) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith
    _ = Real.sqrt (s ^ 2 + w ^ 2) + d := Real.sqrt_sq (by positivity)

-- Changing the length and the datum: the residual changes in a controlled way.
theorem p128_res_le (l l' : ℝ) (hl : 0 < l) (hl' : 0 < l') (K : ℝ) (hK : 0 ≤ K)
    (h1 : Real.sqrt l' ≤ K * Real.sqrt l) (h2 : (Real.sqrt l')⁻¹ ≤ K * (Real.sqrt l)⁻¹)
    (f f' : L2) (v : H1Data) :
    residual l' f' v ≤ K * residual l f v + Real.sqrt l' * ‖f - f'‖ := by
  change Real.sqrt ((Real.sqrt l' * ‖v.1.1 - f'‖) ^ 2 + ((Real.sqrt l')⁻¹ * ‖v.1.2‖) ^ 2) ≤
    K * Real.sqrt ((Real.sqrt l * ‖v.1.1 - f‖) ^ 2 + ((Real.sqrt l)⁻¹ * ‖v.1.2‖) ^ 2) +
      Real.sqrt l' * ‖f - f'‖
  have ha : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have ha' : 0 < Real.sqrt l' := Real.sqrt_pos.2 hl'
  have hX' : ‖v.1.1 - f'‖ ≤ ‖v.1.1 - f‖ + ‖f - f'‖ := by
    have e : v.1.1 - f' = (v.1.1 - f) + (f - f') := by abel
    rw [e]
    exact norm_add_le _ _
  have hX0 : 0 ≤ ‖v.1.1 - f‖ := norm_nonneg _
  have hY0 : 0 ≤ ‖v.1.2‖ := norm_nonneg _
  have hd0 : 0 ≤ ‖f - f'‖ := norm_nonneg _
  have step1 := p128_mink (u := Real.sqrt l' * ‖v.1.1 - f'‖) (s := Real.sqrt l' * ‖v.1.1 - f‖)
    (d := Real.sqrt l' * ‖f - f'‖) (w := (Real.sqrt l')⁻¹ * ‖v.1.2‖)
    (by positivity) (by positivity) (by positivity)
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hX' ha'.le)
  have e1 : Real.sqrt l' * ‖v.1.1 - f‖ ≤ K * (Real.sqrt l * ‖v.1.1 - f‖) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hX0
  have e2 : (Real.sqrt l')⁻¹ * ‖v.1.2‖ ≤ K * ((Real.sqrt l)⁻¹ * ‖v.1.2‖) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hY0
  have q1 := pow_le_pow_left₀ (by positivity) e1 2
  have q2 := pow_le_pow_left₀ (by positivity) e2 2
  have hmain : Real.sqrt ((Real.sqrt l' * ‖v.1.1 - f‖) ^ 2 + ((Real.sqrt l')⁻¹ * ‖v.1.2‖) ^ 2)
      ≤ K * Real.sqrt ((Real.sqrt l * ‖v.1.1 - f‖) ^ 2 + ((Real.sqrt l)⁻¹ * ‖v.1.2‖) ^ 2) := by
     calc Real.sqrt ((Real.sqrt l' * ‖v.1.1 - f‖) ^ 2 + ((Real.sqrt l')⁻¹ * ‖v.1.2‖) ^ 2)
         ≤ Real.sqrt (K ^ 2 * ((Real.sqrt l * ‖v.1.1 - f‖) ^ 2
             + ((Real.sqrt l)⁻¹ * ‖v.1.2‖) ^ 2)) := by
           apply Real.sqrt_le_sqrt
           nlinarith
       _ = K * Real.sqrt ((Real.sqrt l * ‖v.1.1 - f‖) ^ 2 + ((Real.sqrt l)⁻¹ * ‖v.1.2‖) ^ 2) := by
           rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
  linarith [step1, hmain]

-- The pair (0, 0) is admissible.
theorem p128_nonempty : Nonempty H1Data := by
  have hz : ∀ g : I → ℝ, (∫ t : I, (0 : L2) t * g t) = 0 := by
    intro g
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (volume : MeasureTheory.Measure I)] with t ht
    rw [ht]
    simp only [Pi.zero_apply, zero_mul]
  exact ⟨⟨((0 : L2), (0 : L2)), fun φ _ _ _ => by
    show (∫ t : I, (0 : L2) t * deriv φ t) = -(∫ t : I, (0 : L2) t * φ t)
    rw [hz, hz, neg_zero]⟩⟩

theorem p128_bdd (l : ℝ) (f : L2) : BddBelow (Set.range (residual l f)) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact Real.sqrt_nonneg _⟩

theorem p128_side_le (l l' : ℝ) (hl : 0 < l) (hl' : 0 < l') (K : ℝ)
    (h1 : Real.sqrt l' ≤ K * Real.sqrt l) (h2 : (Real.sqrt l')⁻¹ ≤ K * (Real.sqrt l)⁻¹)
    (f f' : L2) :
    side l' f' ≤ K * side l f + Real.sqrt l' * ‖f - f'‖ := by
  have := p128_nonempty
  have ha : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have ha' : 0 < Real.sqrt l' := Real.sqrt_pos.2 hl'
  have hK : 0 < K := by
    by_contra hK
    replace hK : K ≤ 0 := le_of_not_gt hK
    have : K * Real.sqrt l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK ha.le
    linarith
  have key : (side l' f' - Real.sqrt l' * ‖f - f'‖) / K ≤ side l f := by
    unfold side
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨v, rfl⟩
    rw [div_le_iff₀ hK]
    have hs : sInf (Set.range (residual l' f')) ≤ residual l' f' v := csInf_le (p128_bdd l' f') ⟨v, rfl⟩
    have hr := p128_res_le l l' hl hl' K hK.le h1 h2 f f' v
    linarith
  rw [div_le_iff₀ hK] at key
  linarith

-- Continuity of the side infimum along continuous positive lengths and continuous data.
theorem p128_cont {X : Type*} [TopologicalSpace X] (l : X → ℝ) (g : X → L2)
    (hl : Continuous l) (hpos : ∀ x, 0 < l x) (hg : Continuous g) :
    Continuous (fun x => side (l x) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have ha : Continuous (fun x => Real.sqrt (l x)) := hl.sqrt
  have hapos : ∀ x, 0 < Real.sqrt (l x) := fun x => Real.sqrt_pos.2 (hpos x)
  have hne : ∀ x, Real.sqrt (l x) ≠ 0 := fun x => (hapos x).ne'
  have hKc : Continuous (fun x => max (Real.sqrt (l x) / Real.sqrt (l x0))
      (Real.sqrt (l x0) / Real.sqrt (l x))) :=
    (ha.div_const _).max (continuous_const.div ha hne)
  have hKpos : ∀ x, 0 < max (Real.sqrt (l x) / Real.sqrt (l x0))
      (Real.sqrt (l x0) / Real.sqrt (l x)) := fun x =>
    lt_of_lt_of_le (div_pos (hapos x) (hapos x0)) (le_max_left _ _)
  have hK0 : max (Real.sqrt (l x0) / Real.sqrt (l x0))
      (Real.sqrt (l x0) / Real.sqrt (l x0)) = 1 := by
    rw [div_self (hne x0), max_self]
  have hup : ∀ x, side (l x) (g x) ≤ max (Real.sqrt (l x) / Real.sqrt (l x0))
      (Real.sqrt (l x0) / Real.sqrt (l x)) * side (l x0) (g x0)
        + Real.sqrt (l x) * ‖g x0 - g x‖ := by
    intro x
    apply p128_side_le (l x0) (l x) (hpos x0) (hpos x)
    · calc Real.sqrt (l x) = Real.sqrt (l x) / Real.sqrt (l x0) * Real.sqrt (l x0) :=
            (div_mul_cancel₀ _ (hne x0)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hapos x0).le
    · calc (Real.sqrt (l x))⁻¹ = Real.sqrt (l x0) / Real.sqrt (l x) * (Real.sqrt (l x0))⁻¹ := by
            rw [div_mul_eq_mul_div, mul_inv_cancel₀ (hne x0), one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 (hapos x0).le)
  have hlow : ∀ x, side (l x0) (g x0) ≤ max (Real.sqrt (l x) / Real.sqrt (l x0))
      (Real.sqrt (l x0) / Real.sqrt (l x)) * side (l x) (g x)
        + Real.sqrt (l x0) * ‖g x - g x0‖ := by
    intro x
    apply p128_side_le (l x) (l x0) (hpos x) (hpos x0)
    · calc Real.sqrt (l x0) = Real.sqrt (l x0) / Real.sqrt (l x) * Real.sqrt (l x) :=
            (div_mul_cancel₀ _ (hne x)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hapos x).le
    · calc (Real.sqrt (l x0))⁻¹ = Real.sqrt (l x) / Real.sqrt (l x0) * (Real.sqrt (l x))⁻¹ := by
            rw [div_mul_eq_mul_div, mul_inv_cancel₀ (hne x), one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (hapos x).le)
  have hUc : Continuous (fun x => max (Real.sqrt (l x) / Real.sqrt (l x0))
      (Real.sqrt (l x0) / Real.sqrt (l x)) * side (l x0) (g x0)
        + Real.sqrt (l x) * ‖g x0 - g x‖) :=
    (hKc.mul continuous_const).add (ha.mul (continuous_const.sub hg).norm)
  have hLc : Continuous (fun x => (side (l x0) (g x0) - Real.sqrt (l x0) * ‖g x - g x0‖) /
      max (Real.sqrt (l x) / Real.sqrt (l x0)) (Real.sqrt (l x0) / Real.sqrt (l x))) :=
    (continuous_const.sub (continuous_const.mul (hg.sub continuous_const).norm)).div hKc
      (fun x => (hKpos x).ne')
  have hU := hUc.tendsto x0
  have hL := hLc.tendsto x0
  simp only [hK0, sub_self, norm_zero, mul_zero, add_zero, one_mul, sub_zero, div_one] at hU hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun x => ?_) (fun x => hup x)
  show _ ≤ side (l x) (g x)
  rw [div_le_iff₀ (hKpos x)]
  have := hlow x
  linarith

theorem p128_left_cont (f : C(I, ℝ)) : Continuous (leftDatum f) := by
  have hu : Continuous unitPoint := continuous_subtype_val.subtype_mk _
  have hc : Continuous (fun x : Split =>
      f.comp ⟨Set.Icc.convexComb 0 (unitPoint x), Set.Icc.continuous_convexComb _ _⟩) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk ((hu.comp continuous_fst).prodMk continuous_snd)))
  exact (ContinuousMap.toLp (E := ℝ) 2 (volume : MeasureTheory.Measure I) ℝ).continuous.comp hc

theorem p128_right_cont (f : C(I, ℝ)) : Continuous (rightDatum f) := by
  have hu : Continuous unitPoint := continuous_subtype_val.subtype_mk _
  have hc : Continuous (fun x : Split =>
      f.comp ⟨Set.Icc.convexComb (unitPoint x) 1, Set.Icc.continuous_convexComb _ _⟩) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
      ((hu.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)))
  exact (ContinuousMap.toLp (E := ℝ) 2 (volume : MeasureTheory.Measure I) ℝ).continuous.comp hc

end MO254585Corrected

open scoped unitInterval in
open OMA.S_mo_254585 MO254585Corrected Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_254585.main := by
  intro f _
  have h1 := p128_cont (fun x : Split => (x : ℝ)) (leftDatum f) continuous_subtype_val
    (fun x => x.2.1) (p128_left_cont f)
  have h2 := p128_cont (fun x : Split => 1 - (x : ℝ)) (rightDatum f)
    (continuous_const.sub continuous_subtype_val) (fun x => sub_pos.2 x.2.2) (p128_right_cont f)
  exact (h1.pow 2).add (h2.pow 2)
