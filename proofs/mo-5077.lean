import OMAStatements.S_mo_5077

import Mathlib

/-!
# MathOverflow 5077: continuous representations of locally compact totally disconnected groups are locally constant

van Dantzig (an open subgroup inside a compact open neighbourhood of 1) and no small subgroups in GL_n(ℂ).
-/

namespace MO5077Corrected
open OMA.S_mo_5077

-- Squaring estimate in a normed algebra: if the distance d of A from 1 is at most 1/2, then
-- the distance of A * A from 1 is at least 3/2 * d.
theorem p110_sq {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (A : R)
    (h : ‖A - 1‖ ≤ 1 / 2) : 3 / 2 * ‖A - 1‖ ≤ ‖A * A - 1‖ := by
  have e : (2 : ℂ) • (A - 1) = (A * A - 1) - (A - 1) * (A - 1) := by
    rw [two_smul]; noncomm_ring
  have h1 : ‖(2 : ℂ) • (A - 1)‖ = 2 * ‖A - 1‖ := by
    rw [norm_smul]; norm_num
  have h2 : ‖(A * A - 1) - (A - 1) * (A - 1)‖ ≤ ‖A * A - 1‖ + ‖A - 1‖ * ‖A - 1‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  have h3 : ‖A - 1‖ * ‖A - 1‖ ≤ 1 / 2 * ‖A - 1‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [e] at h1
  linarith

-- No small subgroups: if all powers of A stay within distance 1/2 of 1, then A = 1.
theorem p110_nss_gen {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (A : R)
    (h : ∀ k : ℕ, ‖A ^ k - 1‖ ≤ 1 / 2) : A = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖A - 1‖ ≤ ‖A ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp only [pow_zero, one_mul, pow_one, le_refl]
    | succ k ih =>
      have hp : A ^ (2 ^ (k + 1)) = A ^ (2 ^ k) * A ^ (2 ^ k) := by
        rw [pow_succ, pow_mul, sq]
      rw [hp, pow_succ]
      have h4 := p110_sq (A ^ (2 ^ k)) (h _)
      have h5 := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
  by_contra hne
  have hd : 0 < ‖A - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖A - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h6 := key k
  have h7 := h (2 ^ k)
  have h8 : 1 < (3 / 2 : ℝ) ^ k * ‖A - 1‖ := by rwa [div_lt_iff₀ hd] at hk
  linarith

-- The matrix version, with the L1-Linfty operator norm.
theorem p110_nss (n : ℕ) : ∃ N ∈ nhds (1 : Matrix (Fin n) (Fin n) ℂ),
    ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ k : ℕ, A ^ k ∈ N) → A = 1 := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  refine ⟨Metric.closedBall 1 (1 / 2), Metric.closedBall_mem_nhds _ (by norm_num),
    fun A hA => p110_nss_gen A fun k => ?_⟩
  have := hA k
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

-- For a compact open set W there is a neighbourhood T of 1 with W * T inside W.
theorem p110_mul_nhds {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Set G} (hc : IsCompact W) (ho : IsOpen W) :
    ∃ T ∈ nhds (1 : G), ∀ w ∈ W, ∀ t ∈ T, w * t ∈ W := by
  refine hc.induction_on (p := fun S => ∃ T ∈ nhds (1 : G), ∀ w ∈ S, ∀ t ∈ T, w * t ∈ W)
    ?_ ?_ ?_ ?_
  · exact ⟨Set.univ, Filter.univ_mem, fun w hw => absurd hw (Set.notMem_empty w)⟩
  · rintro s t hst ⟨T, hT, hT'⟩
    exact ⟨T, hT, fun w hw => hT' w (hst hw)⟩
  · rintro s t ⟨T1, h1, h1'⟩ ⟨T2, h2, h2'⟩
    exact ⟨T1 ∩ T2, Filter.inter_mem h1 h2, fun w hw x hx =>
      hw.elim (fun hw => h1' w hw x hx.1) (fun hw => h2' w hw x hx.2)⟩
  · intro x hx
    have hx' : x * 1 ∈ W := by rwa [mul_one]
    have hm : (fun p : G × G => p.1 * p.2) ⁻¹' W ∈ nhds (x, (1 : G)) :=
      continuous_mul.continuousAt.preimage_mem_nhds (ho.mem_nhds hx')
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hm
    exact ⟨u, mem_nhdsWithin_of_mem_nhds hu, v, hv, fun w hw t ht => huv (Set.mk_mem_prod hw ht)⟩

-- van Dantzig: a compact open neighbourhood of 1 contains an open subgroup.
theorem p110_vd {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Set G} (hc : IsCompact W) (ho : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ W := by
  obtain ⟨T, hT, hTW⟩ := p110_mul_nhds hc ho
  have hT' : T ∈ nhds ((fun t : G => t⁻¹) 1) := by
    show T ∈ nhds ((1 : G)⁻¹)
    rwa [inv_one]
  have hTi : (fun t : G => t⁻¹) ⁻¹' T ∈ nhds (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds hT'
  refine ⟨Subgroup.closure (T ∩ (fun t : G => t⁻¹) ⁻¹' T),
    Subgroup.isOpen_of_mem_nhds _
      (Filter.mem_of_superset (Filter.inter_mem hT hTi) Subgroup.subset_closure), ?_⟩
  intro x hx
  have key : ∀ w ∈ W, w * x ∈ W := by
    refine Subgroup.closure_induction'' (p := fun x _ => ∀ w ∈ W, w * x ∈ W) ?_ ?_ ?_ ?_ hx
    · intro y hy w hw
      exact hTW w hw y hy.1
    · intro y hy w hw
      exact hTW w hw y⁻¹ hy.2
    · intro w hw
      rwa [mul_one]
    · intro y z _ _ hy hz w hw
      rw [← mul_assoc]
      exact hz _ (hy w hw)
  simpa only [one_mul] using key 1 h1

-- A continuous representation is trivial on an open subgroup.
theorem p110_ker (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] [LocallyCompactSpace G] (n : ℕ) (ρ : G →* GL (Fin n) ℂ)
    (hρ : Continuous ρ) : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ h ∈ H, ρ h = 1 := by
  have : T2Space G := inferInstance
  obtain ⟨N, hN, hNA⟩ := p110_nss n
  let f : G → Matrix (Fin n) (Fin n) ℂ := fun g => ((ρ g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hfc : Continuous f := Units.continuous_val.comp hρ
  have hf1 : f 1 = 1 := by
    simp only [f, map_one, Units.val_one]
  have hN' : N ∈ nhds (f 1) := by rwa [hf1]
  have hfN : f ⁻¹' N ∈ nhds (1 : G) := hfc.continuousAt.preimage_mem_nhds hN'
  obtain ⟨O, hOs, hOo, hO1⟩ := mem_nhds_iff.mp hfN
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨W, hWc, hW1, hWs⟩ := (loc_compact_Haus_tot_disc_of_zero_dim (H := G)).exists_subset_of_mem_open
    (Set.mem_inter hO1 (mem_interior_iff_mem_nhds.mpr hK1)) (hOo.inter isOpen_interior)
  have hWc' : IsClopen W := hWc
  have hWk : IsCompact W :=
    hK.of_isClosed_subset hWc'.isClosed (hWs.trans (Set.inter_subset_right.trans interior_subset))
  obtain ⟨H, hHo, hHW⟩ := p110_vd hWk hWc'.isOpen hW1
  refine ⟨H, hHo, fun h hh => ?_⟩
  have hfh : f h = 1 := hNA _ fun k => by
    have hk : h ^ k ∈ W := hHW (H.pow_mem hh k)
    have hk' : f (h ^ k) ∈ N := hOs (hWs hk).1
    simpa only [f, map_pow, Units.val_pow_eq_pow_val] using hk'
  exact Units.ext hfh

end MO5077Corrected

open OMA.S_mo_5077 MO5077Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_5077.main := by
  intro G _ _ _ _ _ n ρ hρ U
  obtain ⟨H, hHo, hH⟩ := p110_ker G n ρ hρ
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (H : Set G), fun y hy => ?_,
    hHo.preimage (continuous_const.mul continuous_id), ?_⟩
  · have hy' := hH _ hy
    rw [map_mul, map_inv, inv_mul_eq_one] at hy'
    show ρ y ∈ U
    rw [← hy']
    exact hx
  · show x⁻¹ * x ∈ H
    rw [inv_mul_cancel]
    exact H.one_mem
