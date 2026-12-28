import OMAStatements.S_mo_225259

import Mathlib

/-!
# MO 225259: fractional order of contact of smooth curves

Core lemma for curves of class C^(m+1): Taylor's formula with little-o remainder for f − g. If the derivatives agree up to
order m, then f − g = O(t^(m+1)) = o(|t|^r) for r < m+1. Conversely, if f − g = o(|t|^r) with r ≥ m, then by induction on
j ≤ m the j-th Taylor term is o(t^j), which forces the j-th derivatives to agree. Both parts of `main` follow, since
analytic and C^∞ curves are C^(m+1).
-/

namespace Mo225259Corrected
open OMA.S_mo_225259 Filter Asymptotics
open scoped Topology

-- MODULE 1: |t|^(m+1) = o(|t|^r) at 0 for r < m+1
theorem p500_A (m : ℕ) (r : ℝ) (hr : r < (m : ℝ) + 1) :
    (fun t : ℝ => t ^ (m + 1)) =o[nhds 0] (fun t : ℝ => |t| ^ r) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hp : 0 < (m : ℝ) + 1 - r := by linarith
  have hcont : ContinuousAt (fun t : ℝ => |t| ^ ((m : ℝ) + 1 - r)) 0 := by
    have h1 : ContinuousAt (fun x : ℝ => x ^ ((m : ℝ) + 1 - r)) |(0 : ℝ)| :=
      Real.continuousAt_rpow_const _ _ (Or.inr hp.le)
    exact ContinuousAt.comp (f := fun t : ℝ => |t|) h1 continuous_abs.continuousAt
  have h0 : |(0 : ℝ)| ^ ((m : ℝ) + 1 - r) < c := by
    rw [abs_zero, Real.zero_rpow hp.ne']
    exact hc
  have hev : ∀ᶠ t : ℝ in nhds 0, |t| ^ ((m : ℝ) + 1 - r) < c :=
    Filter.Tendsto.eventually hcont (eventually_lt_nhds h0)
  filter_upwards [hev] with t ht
  rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [abs_zero, zero_pow (Nat.succ_ne_zero m)]
    exact mul_nonneg hc.le (Real.rpow_nonneg le_rfl r)
  · have hpos : 0 < |t| := abs_pos.mpr ht0
    have e : |t| ^ (m + 1) = |t| ^ r * |t| ^ ((m : ℝ) + 1 - r) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg hpos.le r)

-- MODULE 2: |t|^r = O(t^j) at 0 for j ≤ r
theorem p500_B (j : ℕ) (r : ℝ) (hr : (j : ℝ) ≤ r) :
    (fun t : ℝ => |t| ^ r) =O[nhds 0] (fun t : ℝ => t ^ j) := by
  apply Asymptotics.IsBigO.of_bound'
  have h0 : |(0 : ℝ)| < 1 := by
    rw [abs_zero]
    exact one_pos
  have hev : ∀ᶠ t : ℝ in nhds 0, |t| < 1 :=
    Filter.Tendsto.eventually (continuous_abs.continuousAt (x := (0 : ℝ))) (eventually_lt_nhds h0)
  filter_upwards [hev] with t ht
  rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht.le (Nat.cast_nonneg j) hr

-- MODULE 3: Taylor with little-o remainder for the difference of two curves, explicit sum
theorem p500_T {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : ℝ → E) (n : ℕ)
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (hg : ContDiff ℝ (n : WithTop ℕ∞) g) :
    (fun t : ℝ => (f t - g t) - ∑ k ∈ Finset.range (n + 1),
      (((k.factorial : ℝ))⁻¹ * t ^ k) • (iteratedDeriv k f 0 - iteratedDeriv k g 0))
      =o[nhds 0] (fun t : ℝ => t ^ n) := by
  have hF := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hf
  have hG := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hg
  have h := Asymptotics.IsLittleO.sub hF hG
  simp only [sub_zero] at h
  refine Asymptotics.IsLittleO.congr_left h ?_
  intro t
  rw [taylor_within_apply, taylor_within_apply]
  simp only [iteratedDerivWithin_univ, sub_zero, smul_sub, Finset.sum_sub_distrib]
  abel

-- MODULE 4: the equivalence for curves of class C^(m+1)
theorem p500_core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : ℝ → E) (m : ℕ) (r : ℝ)
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) (hg : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g)
    (h1 : (m : ℝ) ≤ r) (h2 : r < (m : ℝ) + 1) :
    ((fun t => f t - g t) =o[nhds 0] (fun t : ℝ => |t| ^ r)) ↔
      ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  constructor
  · intro ho
    have key : ∀ j, j ≤ m → (∀ k < j, iteratedDeriv k f 0 = iteratedDeriv k g 0) →
        iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
      intro j hj hk
      have hjm : ((j : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.mpr (Nat.le_succ_of_le hj)
      have hT := p500_T f g j (ContDiff.of_le hf hjm) (ContDiff.of_le hg hjm)
      have hjr : (j : ℝ) ≤ r := le_trans (Nat.cast_le.mpr hj) h1
      have hB : (fun t : ℝ => f t - g t) =o[nhds 0] (fun t : ℝ => t ^ j) :=
        Asymptotics.IsLittleO.trans_isBigO ho (p500_B j r hjr)
      have hS : (fun t : ℝ => ((j.factorial : ℝ)⁻¹ * t ^ j) •
          (iteratedDeriv j f 0 - iteratedDeriv j g 0)) =o[nhds 0] (fun t : ℝ => t ^ j) := by
        refine Asymptotics.IsLittleO.congr_left (Asymptotics.IsLittleO.sub hB hT) ?_
        intro t
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, sub_sub_cancel]
        intro k hk'
        rw [hk k (Finset.mem_range.mp hk'), sub_self, smul_zero]
      by_contra hne
      have hd : 0 < ‖iteratedDeriv j f 0 - iteratedDeriv j g 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hfac : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hA : 0 < (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j f 0 - iteratedDeriv j g 0‖ :=
        mul_pos (inv_pos.mpr hfac) hd
      have hev := Asymptotics.IsLittleO.def hS (half_pos hA)
      have hev' := eventually_nhdsWithin_of_eventually_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)) hev
      obtain ⟨t, ht, htne⟩ := (Filter.Eventually.and hev' self_mem_nhdsWithin).exists
      have htne' : t ≠ 0 := htne
      rw [norm_smul, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hfac] at ht
      have hpow : 0 < |t| ^ j := pow_pos (abs_pos.mpr htne') j
      nlinarith [mul_pos hA hpow]
    have all : ∀ j, j ≤ m → iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        exact key j hj (fun k hk => ih k hk (le_of_lt (lt_of_lt_of_le hk hj)))
    exact all
  · intro hjet
    have hT := p500_T f g (m + 1) hf hg
    have hS : (fun t : ℝ => ∑ k ∈ Finset.range (m + 1 + 1),
        (((k.factorial : ℝ))⁻¹ * t ^ k) • (iteratedDeriv k f 0 - iteratedDeriv k g 0))
        =O[nhds 0] (fun t : ℝ => t ^ (m + 1)) := by
      apply Asymptotics.isBigO_of_le'
        (c := ((m + 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv (m + 1) f 0 - iteratedDeriv (m + 1) g 0‖)
      intro t
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, norm_smul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg ((m + 1).factorial)))]
      · exact le_of_eq (by ring)
      · intro k hk
        rw [hjet k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), sub_self, smul_zero]
    have hO : (fun t : ℝ => f t - g t) =O[nhds 0] (fun t : ℝ => t ^ (m + 1)) := by
      refine Asymptotics.IsBigO.congr_left (Asymptotics.IsLittleO.add_isBigO hT hS) ?_
      intro t
      exact sub_add_cancel _ _
    exact Asymptotics.IsBigO.trans_isLittleO hO (p500_A m r h2)

end Mo225259Corrected

open scoped Topology in
open OMA.S_mo_225259 Mo225259Corrected Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_225259.main := by
  have hle : ∀ m : ℕ, ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    intro m
    exact WithTop.coe_le_coe.mpr le_top
  constructor
  · intro E _ _ f g m r hf hg h1 h2
    exact p500_core f g m r (ContDiff.of_le hf le_top) (ContDiff.of_le hg le_top) h1 h2
  · intro E _ _ f g m r hf hg h1 h2
    exact p500_core f g m r (ContDiff.of_le hf (hle m)) (ContDiff.of_le hg (hle m)) h1 h2
