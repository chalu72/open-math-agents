import OMAStatements.S_mo_259250

import Mathlib

/-!
# Continuous partial derivatives without continuity

f(x, y) = 1 if x ≠ 0 and v(x) = v(y), and 0 otherwise (v the valuation of K). If v(h) < v(a) then
v(a + h) = v(a), so in each variable f is locally constant: both partial derivatives exist everywhere and are
identically 0. But f(t, t) = 1 for every t ≠ 0 and f(0, 0) = 0, so f is not continuous at the origin.
The first two conjuncts: the difference quotient of x² is h (characteristic 2), and (x + t)² = x² forces t = 0.
-/

namespace Mo259250Corrected
open OMA.S_mo_259250 Filter
open scoped Topology

theorem p437_ball {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (a : F) (ha : a ≠ 0) :
    {h : F | hv.v h < hv.v a} ∈ nhds (0 : F) := by
  rw [Valued.mem_nhds_zero]
  have h' : hv.v.restrict a ≠ 0 := by
    intro h0
    exact ha ((Valuation.zero_iff hv.v).mp ((Valuation.restrict_eq_zero_iff hv.v).mp h0))
  refine ⟨Units.mk0 _ h', ?_⟩
  intro y hy
  exact (Valuation.restrict_lt_iff hv.v).mp hy

theorem p437_small {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (π : F) (hπ0 : π ≠ 0) (hπ : hv.v π < 1) :
    ∀ s ∈ nhds (0 : F), ∃ t ∈ s, t ≠ 0 := by
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  obtain ⟨γ, hγ⟩ := hs
  have hsur : ∃ a, hv.v.restrict a = γ.1 :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ γ.1
  obtain ⟨a, ha⟩ := hsur
  have hva : hv.v a ≠ 0 := by
    intro h0
    have h1 : hv.v.restrict a = 0 := (Valuation.restrict_eq_zero_iff hv.v).mpr h0
    rw [ha] at h1
    exact γ.ne_zero h1
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff hv.v).mp hva
  refine ⟨a * π, hγ ?_, mul_ne_zero ha0 hπ0⟩
  show hv.v.restrict (a * π) < γ.1
  rw [← ha, Valuation.restrict_lt_iff, Valuation.map_mul]
  calc hv.v a * hv.v π < hv.v a * 1 := mul_lt_mul_of_pos_left hπ (zero_lt_iff.mpr hva)
    _ = hv.v a := mul_one _

noncomputable def p437_g {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (a b : F) : F :=
  @ite F (a ≠ 0 ∧ hv.v a = hv.v b) (Classical.propDecidable _) 1 0

theorem p437_g_congr {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (a b c d : F)
    (h : (a ≠ 0 ∧ hv.v a = hv.v b) ↔ (c ≠ 0 ∧ hv.v c = hv.v d)) :
    p437_g a b = p437_g c d := by
  unfold p437_g
  by_cases hp : a ≠ 0 ∧ hv.v a = hv.v b
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem p437_X {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (x y : F) :
    ∀ᶠ h in nhds (0 : F), p437_g (x + h) y = p437_g x y := by
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      refine Filter.Eventually.of_forall (fun h => p437_g_congr _ _ _ _ ?_)
      constructor
      · rintro ⟨h1, h2⟩
        exact absurd ((Valuation.zero_iff hv.v).mp (h2.trans (Valuation.map_zero hv.v))) h1
      · rintro ⟨h1, _⟩
        exact absurd rfl h1
    · filter_upwards [p437_ball y hy] with h hh
      have hh' : hv.v h < hv.v y := hh
      refine p437_g_congr _ _ _ _ ?_
      constructor
      · rintro ⟨_, h2⟩
        rw [zero_add] at h2
        exact absurd h2 (ne_of_lt hh')
      · rintro ⟨h1, _⟩
        exact absurd rfl h1
  · filter_upwards [p437_ball x hx] with h hh
    have hh' : hv.v h < hv.v x := hh
    have he : hv.v (x + h) = hv.v x := Valuation.map_add_eq_of_lt_left hv.v hh'
    have hne : x + h ≠ 0 := by
      intro h0
      rw [h0, Valuation.map_zero] at he
      exact hx ((Valuation.zero_iff hv.v).mp he.symm)
    refine p437_g_congr _ _ _ _ ?_
    rw [he]
    exact ⟨fun h1 => ⟨hx, h1.2⟩, fun h1 => ⟨hne, h1.2⟩⟩

theorem p437_Y {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (x y : F) :
    ∀ᶠ h in nhds (0 : F), p437_g x (y + h) = p437_g x y := by
  by_cases hx : x = 0
  · subst hx
    refine Filter.Eventually.of_forall (fun h => p437_g_congr _ _ _ _ ?_)
    exact ⟨fun h1 => absurd rfl h1.1, fun h1 => absurd rfl h1.1⟩
  · by_cases hy : y = 0
    · subst hy
      filter_upwards [p437_ball x hx] with h hh
      have hh' : hv.v h < hv.v x := hh
      refine p437_g_congr _ _ _ _ ?_
      constructor
      · rintro ⟨_, h2⟩
        rw [zero_add] at h2
        exact absurd h2.symm (ne_of_lt hh')
      · rintro ⟨_, h2⟩
        rw [Valuation.map_zero] at h2
        exact absurd ((Valuation.zero_iff hv.v).mp h2) hx
    · filter_upwards [p437_ball y hy] with h hh
      have hh' : hv.v h < hv.v y := hh
      have he : hv.v (y + h) = hv.v y := Valuation.map_add_eq_of_lt_left hv.v hh'
      refine p437_g_congr _ _ _ _ ?_
      rw [he]

theorem p437_tendsto_zero {F : Type*} [Field F] [TopologicalSpace F] (u : F → F) (c : F)
    (h : ∀ᶠ t in nhds (0 : F), u t = c) :
    Filter.Tendsto (fun t : F => (u t - c) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  show (0 : F) = (u t - c) / t
  rw [ht, sub_self, zero_div]

theorem p437_not_cont {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued F Γ₀] (hs : ∀ s ∈ nhds (0 : F), ∃ t ∈ s, t ≠ 0) :
    ¬ ContinuousAt (fun p : F × F => p437_g p.1 p.2) (0, 0) := by
  intro hc
  have h00 : p437_g (0 : F) 0 = 0 := by
    unfold p437_g
    exact if_neg (fun h => h.1 rfl)
  have hW : {z : F | hv.v z < hv.v 1} ∈ nhds (p437_g (0 : F) 0) := by
    rw [h00]
    exact p437_ball 1 one_ne_zero
  have hpre := hc hW
  rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := hpre
  obtain ⟨t, ht, ht0⟩ := hs _ (Filter.inter_mem hU hV)
  have hmem := hUV (Set.mk_mem_prod ht.1 ht.2)
  have h1 : p437_g t t = 1 := by
    unfold p437_g
    exact if_pos ⟨ht0, rfl⟩
  have hmem' : hv.v (p437_g t t) < hv.v 1 := hmem
  rw [h1] at hmem'
  exact lt_irrefl _ hmem'

theorem p437_two : (2 : K) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have h2 := congrArg (algebraMap (ZMod 2) K) h
  rwa [map_ofNat, map_zero] at h2

theorem p437_pi_val :
    (Valued.v (HahnSeries.single (1 : ℤ) (1 : ZMod 2) : K) : WithZero (Multiplicative ℤ))
      = WithZero.exp (-(1 : ℤ)) :=
  LaurentSeries.valuation_single_zpow (K := ZMod 2) 1

theorem p437_K_small : ∀ s ∈ nhds (0 : K), ∃ t ∈ s, t ≠ 0 := by
  have hlt : (Valued.v (HahnSeries.single (1 : ℤ) (1 : ZMod 2) : K) : WithZero (Multiplicative ℤ))
      < 1 := by
    rw [p437_pi_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact neg_one_lt_zero
  have hne : (HahnSeries.single (1 : ℤ) (1 : ZMod 2) : K) ≠ 0 := by
    intro h0
    have hv0 := p437_pi_val
    rw [h0, Valuation.map_zero] at hv0
    exact WithZero.exp_ne_zero hv0.symm
  exact p437_small _ hne hlt

end Mo259250Corrected

open scoped Topology in
open OMA.S_mo_259250 Mo259250Corrected Filter in
theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine Filter.Tendsto.congr' ?_ (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    show h = ((x+h)^2-x^2)/h
    rw [eq_div_iff hh0]
    have h2 : (x+h)^2-x^2 = 2 * (x * h) + h * h := by ring
    rw [h2, p437_two, zero_mul, zero_add]
  · rintro ⟨U, hU, ⟨x, hx⟩, hsq⟩
    have hc : ContinuousAt (fun t : K => x + t) 0 := (continuous_const_add x).continuousAt
    have hUx : U ∈ nhds (x + 0) := by
      rw [add_zero]
      exact hU.mem_nhds hx
    obtain ⟨t, ht, ht0⟩ := p437_K_small _ (hc hUx)
    have h1 : (x + t)^2 = x^2 := hsq _ ht _ hx
    have h2 : (x + t)^2 - x^2 = 2 * (x * t) + t * t := by ring
    rw [h1, sub_self, p437_two, zero_mul, zero_add] at h2
    exact ht0 (mul_self_eq_zero.mp h2.symm)
  · refine ⟨fun p => p437_g p.1 p.2, fun _ => 0, fun _ => 0, continuous_const, continuous_const,
      ?_, ?_, ?_⟩
    · intro x y
      exact p437_tendsto_zero (fun h => p437_g (x + h) y) (p437_g x y) (p437_X x y)
    · intro x y
      exact p437_tendsto_zero (fun h => p437_g x (y + h)) (p437_g x y) (p437_Y x y)
    · exact p437_not_cont p437_K_small
