import OMAStatements.S_mo_378422

import Mathlib

/-!
# MathOverflow 378422, unital reading: `M_2(ℂ)` is the only example

`p280_key`: a unital C*-algebra A whose set P of non trivial projections is nonempty, compact and connected is
star-isomorphic to `M_2(ℂ)`. Take p in P and V = pA(1 − p).
M1: the unitary orbit of p lies in P. For x in V put q_x = exp(x − x*) p exp(x − x*)*; the map x ↦ p q_x (1 − p)
has derivative −id on V at 0, so ‖q_x − q_y‖ ≥ c‖x − y‖ near 0. A sequence in a small sphere of V without a Cauchy
subsequence (Riesz) would give one in the compact set; hence V is finite-dimensional.
M2: nearby idempotents are similar (z = 1 − (a − b)(2a − 1)), so by connectedness any two elements of P are
similar; in particular 1 − p = z p z⁻¹.
M3: A is a linear image of V⁴, so A is finite-dimensional.
M4: a projection q ≤ p in P is similar to p, and in finite dimension this forces q = p; so p is minimal, and so
is 1 − p.
M5: for a minimal projection p in a finite-dimensional C*-algebra, pAp = ℂp (real functional calculus, finite
spectrum).
M7, M6: x₀ = p z ≠ 0 lies in V, x₀ x₀* = c p with c > 0; with x = x₀/√c the elements p, x, x*, 1 − p are matrix
units and span A, which gives the isomorphism with `M_2(ℂ)`.
-/

namespace Mo378422Corrected
open OMA.S_mo_378422

/-- The corner `p A (1 - p)` as a complex subspace. -/
def p280_V {A : Type*} [Ring A] [Algebra ℂ A] (p : A) : Submodule ℂ A where
  carrier := {x | p * x = x ∧ x * p = 0}
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨mul_zero p, zero_mul p⟩
  smul_mem' := by
    intro c a ha
    exact ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2, smul_zero]⟩

-- ===== MODULE M1 (compactness gives a finite-dimensional corner)
theorem p280_M1_deriv {A : Type*} [CStarAlgebra A] (p : A) :
    ∃ D : A →L[ℝ] A,
      HasStrictFDerivAt (fun x : A => p * (NormedSpace.exp (x - star x) * p *
        NormedSpace.exp (-(x - star x))) * (1 - p)) D 0 ∧
      ∀ h : A, D h = p * ((h - star h) * p - p * (h - star h)) * (1 - p) := by
  have hS : HasStrictFDerivAt (fun x : A => x - star x)
      (ContinuousLinearMap.id ℝ A - ((starL' ℝ : A ≃L[ℝ] A) : A →L[ℝ] A)) 0 :=
    (hasStrictFDerivAt_id (0 : A)).sub ((starL' ℝ : A ≃L[ℝ] A) : A →L[ℝ] A).hasStrictFDerivAt
  have hE : HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A)
      ((fun x : A => x - star x) 0) := by
    simpa using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A))
  have hE' : HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A)
      ((fun x : A => -(x - star x)) 0) := by
    simpa using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A))
  have h1 : HasStrictFDerivAt (fun x : A => NormedSpace.exp (x - star x)) _ 0 :=
    HasStrictFDerivAt.comp (x := (0 : A)) hE hS
  have h2 : HasStrictFDerivAt (fun x : A => NormedSpace.exp (-(x - star x))) _ 0 :=
    HasStrictFDerivAt.comp (x := (0 : A)) hE' (HasStrictFDerivAt.fun_neg hS)
  have h3 := HasStrictFDerivAt.mul_const' (HasStrictFDerivAt.const_mul
    (HasStrictFDerivAt.fun_mul' (HasStrictFDerivAt.mul_const' h1 p) h2) p) (1 - p)
  refine ⟨_, h3, fun h => ?_⟩
  simp only [MulOpposite.op_sub, MulOpposite.op_one, star_zero, sub_self, NormedSpace.exp_zero,
    one_mul, neg_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, neg_zero,
    one_smul, smul_add, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, starL'_apply, one_apply_eq_self, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_sub, MulOpposite.unop_one, MulOpposite.unop_op]
  noncomm_ring

theorem p280_exp_unitary {A : Type*} [CStarAlgebra A] (k : A) (hk : star k = -k) :
    star (NormedSpace.exp k) = NormedSpace.exp (-k) ∧
      star (NormedSpace.exp k) * NormedSpace.exp k = 1 ∧
      NormedSpace.exp k * star (NormedSpace.exp k) = 1 := by
  let _i : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : star (NormedSpace.exp k) = NormedSpace.exp (-k) := by
    rw [NormedSpace.star_exp, hk]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl k)),
      neg_add_cancel, NormedSpace.exp_zero]
  · rw [h1, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl k)),
      add_neg_cancel, NormedSpace.exp_zero]

theorem p280_M1 {A : Type*} [CStarAlgebra A] (p : A) (hsa : IsSelfAdjoint p)
    (K : Set A) (hK : IsCompact K)
    (hmem : ∀ u : A, star u * u = 1 → u * star u = 1 → u * p * star u ∈ K) :
    FiniteDimensional ℂ (p280_V p) := by
  by_contra hfd
  obtain ⟨R, f, hR, hfR, hfsep⟩ := exists_seq_norm_le_one_le_norm_sub hfd
  obtain ⟨D, hD, hDv⟩ := p280_M1_deriv p
  obtain ⟨s, hs, happ⟩ :=
    hD.approximates_deriv_on_nhds (c := (1 / 2 : NNReal)) (Or.inr (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ / (2 * R) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htR : t * R < δ := by
    rw [ht]
    have h5 : δ / (2 * R) * R = δ / 2 := by field_simp
    rw [h5]
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℕ → A, x = fun n => (t : ℂ) • (f n : A) := ⟨_, rfl⟩
  have hxV : ∀ n, x n ∈ p280_V p := by
    intro n
    rw [hx]
    exact (p280_V p).smul_mem _ (f n).2
  have hnt : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hxs : ∀ n, x n ∈ s := by
    intro n
    apply hball
    rw [mem_ball_zero_iff, hx]
    show ‖(t : ℂ) • (f n : A)‖ < δ
    rw [norm_smul, hnt]
    have h5 : ‖(f n : A)‖ ≤ R := hfR n
    nlinarith
  have hsep : ∀ m n, m ≠ n → t ≤ ‖x m - x n‖ := by
    intro m n hmn
    have h5 : x m - x n = (t : ℂ) • (((f m - f n : p280_V p)) : A) := by
      rw [hx]
      show (t : ℂ) • (f m : A) - (t : ℂ) • (f n : A) = _
      rw [← smul_sub]
      rfl
    have h6 : 1 ≤ ‖(((f m - f n : p280_V p)) : A)‖ := hfsep hmn
    rw [h5, norm_smul, hnt]
    nlinarith
  have hDV : ∀ h ∈ p280_V p, D h = -h := by
    intro h hh
    obtain ⟨h1, h2⟩ := hh
    have hps : p * star h = 0 := by
      have h5 := congrArg star h2
      rwa [star_mul, hsa.star_eq, star_zero] at h5
    have hsp : star h * p = star h := by
      have h5 := congrArg star h1
      rwa [star_mul, hsa.star_eq] at h5
    have e1 : (h - star h) * p = - star h := by rw [sub_mul, h2, hsp, zero_sub]
    have e2 : p * (h - star h) = h := by rw [mul_sub, h1, hps, sub_zero]
    have e3 : p * (-star h - h) = -h := by rw [mul_sub, mul_neg, hps, neg_zero, zero_sub, h1]
    rw [hDv, e1, e2, e3, mul_sub, mul_one, neg_mul, h2, neg_zero, sub_zero]
  obtain ⟨q, hq⟩ : ∃ q : ℕ → A, q = fun n => NormedSpace.exp (x n - star (x n)) * p *
      star (NormedSpace.exp (x n - star (x n))) := ⟨_, rfl⟩
  have hstar : ∀ k : A, star k = -k →
      star (NormedSpace.exp k) = NormedSpace.exp (-k) := fun k hk => (p280_exp_unitary k hk).1
  have hsk : ∀ n, star (x n - star (x n)) = -(x n - star (x n)) := by
    intro n
    rw [star_sub, star_star, neg_sub]
  have hqK : ∀ n, q n ∈ K := by
    intro n
    rw [hq]
    exact hmem _ (p280_exp_unitary _ (hsk n)).2.1 (p280_exp_unitary _ (hsk n)).2.2
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hqK
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖p‖ * ‖1 - p‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (t / (4 * (C + 1))) (by positivity)
  have hd := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h7 := happ (x (φ N)) (hxs _) (x (φ (N + 1))) (hxs _)
  rw [hDV _ ((p280_V p).sub_mem (hxV _) (hxV _))] at h7
  have h8 := hsep _ _ hne
  have hG : ∀ n, p * (NormedSpace.exp (x n - star (x n)) * p *
        NormedSpace.exp (-(x n - star (x n)))) * (1 - p) = p * q n * (1 - p) := by
    intro n
    have hqn : q n = NormedSpace.exp (x n - star (x n)) * p *
        star (NormedSpace.exp (x n - star (x n))) := by rw [hq]
    rw [hqn, hstar _ (hsk n)]
  simp only [hG] at h7
  have h9 : p * q (φ N) * (1 - p) - p * q (φ (N + 1)) * (1 - p)
      = p * (q (φ N) - q (φ (N + 1))) * (1 - p) := by
    rw [← sub_mul, ← mul_sub]
  rw [h9] at h7
  have h10 : ‖p * (q (φ N) - q (φ (N + 1))) * (1 - p)‖ ≤ C * ‖q (φ N) - q (φ (N + 1))‖ := by
    calc ‖p * (q (φ N) - q (φ (N + 1))) * (1 - p)‖
        ≤ ‖p * (q (φ N) - q (φ (N + 1)))‖ * ‖1 - p‖ := norm_mul_le _ _
      _ ≤ ‖p‖ * ‖q (φ N) - q (φ (N + 1))‖ * ‖1 - p‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = C * ‖q (φ N) - q (φ (N + 1))‖ := by rw [hC]; ring
  have h11 : ‖q (φ N) - q (φ (N + 1))‖ < t / (4 * (C + 1)) := by
    rw [← dist_eq_norm]
    exact hd
  have h12 : ‖x (φ N) - x (φ (N + 1))‖ ≤
      ‖p * (q (φ N) - q (φ (N + 1))) * (1 - p) - -(x (φ N) - x (φ (N + 1)))‖
        + ‖p * (q (φ N) - q (φ (N + 1))) * (1 - p)‖ := by
    have h13 := norm_sub_le (p * (q (φ N) - q (φ (N + 1))) * (1 - p) - -(x (φ N) - x (φ (N + 1))))
      (p * (q (φ N) - q (φ (N + 1))) * (1 - p))
    have h14 : p * (q (φ N) - q (φ (N + 1))) * (1 - p) - -(x (φ N) - x (φ (N + 1)))
        - p * (q (φ N) - q (φ (N + 1))) * (1 - p) = x (φ N) - x (φ (N + 1)) := by abel
    rwa [h14] at h13
  have h15 : C * (t / (4 * (C + 1))) ≤ t / 4 := by
    have h16 : C * (t / (4 * (C + 1))) = (t / 4) * (C / (C + 1)) := by field_simp
    rw [h16]
    have h17 : C / (C + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  have h18 : C * ‖q (φ N) - q (φ (N + 1))‖ ≤ C * (t / (4 * (C + 1))) :=
    mul_le_mul_of_nonneg_left h11.le hC0
  have h19 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [h19] at h7
  linarith

-- ===== MODULE M2 (idempotents in a preconnected set are similar)
theorem p280_M2 {A : Type*} [NormedRing A] [CompleteSpace A] (P : Set A)
    (hP : IsPreconnected P) (hid : ∀ e ∈ P, e * e = e) (p q : A) (hp : p ∈ P) (hq : q ∈ P) :
    ∃ z : Aˣ, q * (z : A) = (z : A) * p := by
  refine hP.induction₂ (fun a b => ∃ z : Aˣ, b * (z : A) = (z : A) * a) ?_ ?_ ?_ hp hq
  · intro a ha
    have haa := hid a ha
    have hpos : (0 : ℝ) < (‖2 * a - 1‖ + 1)⁻¹ := by positivity
    filter_upwards [inter_mem_nhdsWithin P (Metric.ball_mem_nhds a hpos)] with b hb
    obtain ⟨hbP, hb1⟩ := hb
    have hbb := hid b hbP
    have hlt : ‖(a - b) * (2 * a - 1)‖ < 1 := by
      have h1 : ‖a - b‖ < (‖2 * a - 1‖ + 1)⁻¹ := by
        rw [← dist_eq_norm, dist_comm]
        exact hb1
      calc ‖(a - b) * (2 * a - 1)‖ ≤ ‖a - b‖ * ‖2 * a - 1‖ := norm_mul_le _ _
        _ ≤ ‖a - b‖ * (‖2 * a - 1‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (‖2 * a - 1‖ + 1)⁻¹ * (‖2 * a - 1‖ + 1) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    obtain ⟨z, hz⟩ := isUnit_one_sub_of_norm_lt_one hlt
    refine ⟨z, ?_⟩
    rw [hz]
    have hbb' : ∀ c : A, b * (b * c) = b * c := fun c => by rw [← mul_assoc, hbb]
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, two_mul, mul_add, add_mul,
      haa, hbb, hbb']
    abel
  · rintro x y w - - - ⟨z1, h1⟩ ⟨z2, h2⟩
    refine ⟨z2 * z1, ?_⟩
    rw [Units.val_mul, ← mul_assoc, h2, mul_assoc, h1, mul_assoc]
  · rintro x y - - ⟨z, h⟩
    refine ⟨z⁻¹, ?_⟩
    calc x * ((z⁻¹ : Aˣ) : A) = ((z⁻¹ : Aˣ) : A) * ((z : A) * x) * ((z⁻¹ : Aˣ) : A) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((z⁻¹ : Aˣ) : A) * y := by rw [← h, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

-- ===== MODULE M3 (finite-dimensional corner, p similar to 1 - p: finite-dimensional algebra)
theorem p280_M3 {A : Type*} [Ring A] [Algebra ℂ A] (p : A) (hpp : p * p = p) (z : Aˣ)
    (hz : (1 - p) * (z : A) = (z : A) * p) (hV : FiniteDimensional ℂ (p280_V p)) :
    FiniteDimensional ℂ A := by
  have _hV := hV
  obtain ⟨w, hw⟩ : ∃ w : A, w = ((z⁻¹ : Aˣ) : A) := ⟨_, rfl⟩
  have hwz : w * (z : A) = 1 := by rw [hw, Units.inv_mul]
  have hzw : (z : A) * w = 1 := by rw [hw, Units.mul_inv]
  have r1 : p * (z : A) = (z : A) - (z : A) * p := by
    rw [← hz, sub_mul, one_mul, sub_sub_cancel]
  have r2 : p * w = w - w * p := by
    have h1 : p * w = w * ((1 - p) * (z : A)) * w := by
      rw [hz, ← mul_assoc w, hwz, one_mul]
    rw [h1, mul_assoc w, mul_assoc (1 - p), hzw, mul_one, mul_sub, mul_one]
  have r2' : ∀ c : A, p * (w * c) = w * c - w * (p * c) := fun c => by
    rw [← mul_assoc, r2, sub_mul, mul_assoc]
  have r4' : ∀ c : A, w * ((z : A) * c) = c := fun c => by rw [← mul_assoc, hwz, one_mul]
  have r5' : ∀ c : A, (z : A) * (w * c) = c := fun c => by rw [← mul_assoc, hzw, one_mul]
  have hdec : ∀ a : A, p * (a * w) * (1 - p) * (z : A) + p * a * (1 - p)
      + (z : A) * (p * (w * a * w) * (1 - p)) * (z : A)
      + (z : A) * (p * (w * a) * (1 - p)) = a := by
    intro a
    simp only [mul_sub, sub_mul, mul_one, mul_assoc, r1, hwz, r2', r4', r5']
    abel
  have hL : ∀ a : A, p * a * (1 - p) ∈ p280_V p := by
    intro a
    constructor
    · rw [← mul_assoc, ← mul_assoc, hpp]
    · rw [mul_assoc, sub_mul, one_mul, hpp, sub_self, mul_zero]
  let g : ((p280_V p) × (p280_V p)) × ((p280_V p) × (p280_V p)) →ₗ[ℂ] A :=
    { toFun := fun v => (v.1.1 : A) * (z : A) + (v.1.2 : A) + (z : A) * (v.2.1 : A) * (z : A)
        + (z : A) * (v.2.2 : A)
      map_add' := by
        intro v v'
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul, mul_add]
        abel
      map_smul' := by
        intro c v
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add,
          smul_mul_assoc, mul_smul_comm] }
  have hg : Function.Surjective g := by
    intro a
    refine ⟨((⟨_, hL (a * w)⟩, ⟨_, hL a⟩), (⟨_, hL (w * a * w)⟩, ⟨_, hL (w * a)⟩)), ?_⟩
    exact hdec a
  exact Module.Finite.of_surjective g hg

-- ===== MODULE M4 (in a finite-dimensional algebra an idempotent under p and similar to p is p)
theorem p280_M4 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (p q : A) (u : Aˣ)
    (hpp : p * p = p) (hqq : q * q = q) (hqu : q * (u : A) = (u : A) * p)
    (hpq : p * q = q) (hqp : q * p = q) : q = p := by
  let T : A →ₗ[ℂ] A :=
    { toFun := fun a => (u : A) * (p * a) + (1 - p) * a
      map_add' := by
        intro a b
        simp only [mul_add]
        abel
      map_smul' := by
        intro c a
        simp only [mul_smul_comm, smul_add, RingHom.id_apply] }
  have hT : ∀ a, T a = (u : A) * (p * a) + (1 - p) * a := fun a => rfl
  have key : ∀ a : A, p * ((u : A) * (p * a)) = (u : A) * (p * a) := by
    intro a
    rw [← mul_assoc (u : A), ← hqu, mul_assoc q, ← mul_assoc p q, hpq]
  have hpq1 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  have hqq1 : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, hpq1, sub_zero]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [hT] at ha
    have h1 : p * ((u : A) * (p * a) + (1 - p) * a) = 0 := by rw [ha, mul_zero]
    rw [mul_add, key, ← mul_assoc p (1 - p), mul_sub, mul_one, hpp, sub_self, zero_mul,
      add_zero] at h1
    have h2 : p * a = 0 := by
      have h5 := congrArg (fun y => ((u⁻¹ : Aˣ) : A) * y) h1
      simpa using h5
    rw [h1, zero_add, sub_mul, one_mul, h2, sub_zero] at ha
    exact ha
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨a, ha⟩ := hsurj p
  rw [hT] at ha
  have h3 : (1 - p) * ((u : A) * (p * a)) = 0 := by
    rw [← key a, ← mul_assoc, hpq1, zero_mul]
  have h4 : (1 - p) * a = 0 := by
    have h5 : (1 - p) * ((u : A) * (p * a) + (1 - p) * a) = (1 - p) * p := by rw [ha]
    rw [mul_add, h3, zero_add, ← mul_assoc, hqq1, hpq1] at h5
    exact h5
  rw [h4, add_zero] at ha
  have h6 : q * p = p := by
    calc q * p = q * ((u : A) * (p * a)) := by rw [ha]
      _ = q * (q * (u : A) * a) := by rw [← mul_assoc (u : A), ← hqu]
      _ = q * (u : A) * a := by rw [mul_assoc q (u : A) a, ← mul_assoc q q, hqq]
      _ = (u : A) * (p * a) := by rw [hqu, mul_assoc]
      _ = p := ha
  exact hqp.symm.trans h6

-- ===== MODULE M5 (the corner of a minimal projection in a finite-dimensional C*-algebra is ℂ p)
theorem p280_fin_spec {A : Type*} [Ring A] [Algebra ℝ A] [Module.Finite ℝ A] (a : A) :
    (spectrum ℝ a).Finite := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [spectrum.of_subsingleton]
    exact Set.finite_empty
  have hint : IsIntegral ℝ a := IsIntegral.of_finite ℝ a
  have hm0 : minpoly ℝ a ≠ 0 := minpoly.ne_zero hint
  refine (Polynomial.finite_setOfPred_isRoot hm0).subset ?_
  intro x hx
  have h1 := spectrum.subset_polynomial_aeval a (minpoly ℝ a) ⟨x, hx, rfl⟩
  rw [minpoly.aeval, spectrum.zero_eq] at h1
  exact h1

theorem p280_M5_sa {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] (p : A)
    (hmin : ∀ e : A, IsSelfAdjoint e → e * e = e → p * e = e → e = 0 ∨ e = p)
    (a : A) (ha : IsSelfAdjoint a) (hpa : p * a = a) : ∃ r : ℝ, a = (r : ℂ) • p := by
  have _hfr : Module.Finite ℝ A := Module.Finite.trans ℂ A
  have hfin : (spectrum ℝ a).Finite := p280_fin_spec a
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ a) := fun f => hfin.continuousOn f
  by_cases h : ∃ l ∈ spectrum ℝ a, l ≠ 0
  · obtain ⟨l, hl, hl0⟩ := h
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => if t = l then 1 else 0 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => if t = l then l⁻¹ else 0 := ⟨_, rfl⟩
    have hfl : f l = 1 := by
      rw [hf]
      simp
    have he_sa : IsSelfAdjoint (cfc f a) := cfc_predicate f a
    have he_idem : cfc f a * cfc f a = cfc f a := by
      rw [← cfc_mul f f a (hcont f) (hcont f)]
      apply cfc_congr
      intro t _
      rw [hf]
      by_cases ht : t = l <;> simp [ht]
    have hfact : cfc f a = a * cfc g a := by
      have h1 : cfc (fun t => t * g t) a = cfc (fun t : ℝ => t) a * cfc g a :=
        cfc_mul (fun t : ℝ => t) g a (hcont _) (hcont g)
      rw [cfc_id' ℝ a ha] at h1
      rw [← h1]
      apply cfc_congr
      intro t _
      rw [hf, hg]
      by_cases ht : t = l
      · simp [ht, hl0]
      · simp [ht]
    have hpe : p * cfc f a = cfc f a := by rw [hfact, ← mul_assoc, hpa]
    have hne : cfc f a ≠ 0 := by
      intro h0
      have h1 : cfc f a = cfc (0 : ℝ → ℝ) a := by rw [h0, cfc_zero ℝ a]
      have h2 := eqOn_of_cfc_eq_cfc h1 (hcont f) (hcont 0) ha hl
      rw [hfl] at h2
      exact one_ne_zero h2
    have hep : cfc f a = p := (hmin _ he_sa he_idem hpe).resolve_left hne
    have hea : cfc f a * a = l • cfc f a := by
      have h1 : cfc (fun t => f t * t) a = cfc f a * cfc (fun t : ℝ => t) a :=
        cfc_mul f (fun t : ℝ => t) a (hcont f) (hcont _)
      rw [cfc_id' ℝ a ha] at h1
      rw [← h1, ← cfc_const_mul l f a (hcont f)]
      apply cfc_congr
      intro t _
      rw [hf]
      by_cases ht : t = l <;> simp [ht]
    refine ⟨l, ?_⟩
    rw [hep, hpa] at hea
    rw [hea, Complex.coe_smul]
  · have h0 : ∀ t ∈ spectrum ℝ a, t = 0 := by
      intro t ht
      by_contra h1
      exact h ⟨t, ht, h1⟩
    refine ⟨0, ?_⟩
    rw [Complex.ofReal_zero, zero_smul]
    calc a = cfc (fun t : ℝ => t) a := (cfc_id' ℝ a ha).symm
      _ = cfc (0 : ℝ → ℝ) a := cfc_congr (fun t ht => h0 t ht)
      _ = 0 := cfc_zero ℝ a

theorem p280_M5 {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] (p : A)
    (hsa : IsSelfAdjoint p)
    (hmin : ∀ e : A, IsSelfAdjoint e → e * e = e → p * e = e → e = 0 ∨ e = p) :
    ∀ b : A, p * b = b → b * p = b → ∃ c : ℂ, b = c • p := by
  intro b hpb hbp
  have hpsb : p * star b = star b := by
    have h5 := congrArg star hbp
    rwa [star_mul, hsa.star_eq] at h5
  obtain ⟨b1, hb1⟩ : ∃ b1 : A, b1 = b + star b := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2 : A, b2 = Complex.I • (b - star b) := ⟨_, rfl⟩
  have h1sa : IsSelfAdjoint b1 := by
    show star b1 = b1
    rw [hb1, star_add, star_star, add_comm]
  have h2sa : IsSelfAdjoint b2 := by
    show star b2 = b2
    rw [hb2, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  obtain ⟨r1, hr1⟩ := p280_M5_sa p hmin b1 h1sa (by rw [hb1, mul_add, hpb, hpsb])
  obtain ⟨r2, hr2⟩ := p280_M5_sa p hmin b2 h2sa
    (by rw [hb2, mul_smul_comm, mul_sub, hpb, hpsb])
  refine ⟨(1 / 2 : ℂ) * r1 + (-Complex.I / 2) * r2, ?_⟩
  have h5 : -Complex.I / 2 * Complex.I = 1 / 2 := by
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  have h6 : b + star b + (b - star b) = (2 : ℂ) • b := by
    rw [two_smul]
    abel
  rw [add_smul, mul_smul, mul_smul, ← hr1, ← hr2, hb1, hb2, smul_smul, h5, ← smul_add, h6,
    smul_smul]
  norm_num

-- ===== MODULE M6 (matrix units give a bijective star homomorphism onto the 2 x 2 matrices)
theorem p280_M6 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (p x : A)
    (hsa : IsSelfAdjoint p) (hpp : p * p = p) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hpx : p * x = x) (hxp : x * p = 0)
    (hxx : x * star x = p) (hxx' : star x * x = 1 - p)
    (hpAp : ∀ b : A, p * b = b → b * p = b → ∃ c : ℂ, b = c • p)
    (hqAq : ∀ b : A, (1 - p) * b = b → b * (1 - p) = b → ∃ c : ℂ, b = c • (1 - p)) :
    ∃ f : NonUnitalStarAlgHom ℂ A (Matrix (Fin 2) (Fin 2) ℂ), Function.Bijective f := by
  obtain ⟨y, hy⟩ : ∃ y : A, y = star x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : A, q = 1 - p := ⟨_, rfl⟩
  rw [← hq] at hqAq hxx'
  rw [← hy] at hxx hxx'
  have hsy : star y = x := by rw [hy, star_star]
  have hsq : star q = q := by rw [hq, star_sub, star_one, hsa.star_eq]
  have hpy : p * y = 0 := by
    have h5 := congrArg star hxp
    rwa [star_mul, hsa.star_eq, star_zero, ← hy] at h5
  have hyp : y * p = y := by
    have h5 := congrArg star hpx
    rwa [star_mul, hsa.star_eq, ← hy] at h5
  have hpq : p * q = 0 := by rw [hq, mul_sub, mul_one, hpp, sub_self]
  have hqp : q * p = 0 := by rw [hq, sub_mul, one_mul, hpp, sub_self]
  have hqq : q * q = q := by
    calc q * q = q * (1 - p) := by rw [← hq]
      _ = q := by rw [mul_sub, mul_one, hqp, sub_zero]
  have hxx0 : x * x = 0 := by
    calc x * x = x * (p * x) := by rw [hpx]
      _ = 0 := by rw [← mul_assoc, hxp, zero_mul]
  have hxq : x * q = x := by rw [hq, mul_sub, mul_one, hxp, sub_zero]
  have hqx : q * x = 0 := by rw [hq, sub_mul, one_mul, hpx, sub_self]
  have hyy0 : y * y = 0 := by
    have h5 := congrArg star hxx0
    rwa [star_mul, star_zero, ← hy] at h5
  have hyq : y * q = 0 := by rw [hq, mul_sub, mul_one, hyp, sub_self]
  have hqy : q * y = y := by rw [hq, sub_mul, one_mul, hpy, sub_zero]
  have hx0 : x ≠ 0 := by
    intro h
    apply hp0
    rw [← hxx, h, zero_mul]
  have hy0 : y ≠ 0 := by
    intro h
    apply hp0
    rw [← hxx, h, mul_zero]
  have hq0 : q ≠ 0 := by
    intro h
    apply hp1
    rw [hq] at h
    exact (sub_eq_zero.1 h).symm
  obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin 2) (Fin 2) ℂ → A,
      g = fun m => m 0 0 • p + m 0 1 • x + m 1 0 • y + m 1 1 • q := ⟨_, rfl⟩
  have hgv : ∀ m, g m = m 0 0 • p + m 0 1 • x + m 1 0 • y + m 1 1 • q := fun m => by rw [hg]
  have hgadd : ∀ m n, g (m + n) = g m + g n := by
    intro m n
    simp only [hgv, Matrix.add_apply, add_smul]
    abel
  have hgsmul : ∀ (c : ℂ) m, g (c • m) = c • g m := by
    intro c m
    simp only [hgv, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_add]
  have hgmul : ∀ m n, g (m * n) = g m * g n := by
    intro m n
    simp only [hgv, Matrix.mul_apply, Fin.sum_univ_two, add_smul, add_mul, mul_add,
      smul_mul_smul_comm, hpp, hpx, hpy, hpq, hxp, hxx0, hxx, hxq, hyp, hxx', hyy0, hyq, hqp,
      hqx, hqy, hqq, smul_zero, add_zero, zero_add]
    abel
  have hgstar : ∀ m, g (star m) = star (g m) := by
    intro m
    simp only [hgv, Matrix.star_apply, star_add, star_smul, hsa.star_eq, hsy, hsq, ← hy]
    abel
  have hc00 : ∀ m, p * g m * p = m 0 0 • p := by
    intro m
    simp only [hgv, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hpp, hpx, hpy, hpq, hxp,
      smul_zero, add_zero]
  have hc01 : ∀ m, p * g m * q = m 0 1 • x := by
    intro m
    simp only [hgv, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hpp, hpx, hpy, hpq, hxq,
      smul_zero, add_zero, zero_add]
  have hc10 : ∀ m, q * g m * p = m 1 0 • y := by
    intro m
    simp only [hgv, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hyp, hqp, hqx, hqy, hqq,
      smul_zero, add_zero, zero_add]
  have hc11 : ∀ m, q * g m * q = m 1 1 • q := by
    intro m
    simp only [hgv, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hyq, hqp, hqx, hqy, hqq,
      smul_zero, add_zero, zero_add]
  have hginj : Function.Injective g := by
    intro m n hmn
    have e00 : m 0 0 = n 0 0 := by
      have h5 : m 0 0 • p = n 0 0 • p := by rw [← hc00, ← hc00, hmn]
      exact smul_left_injective ℂ hp0 h5
    have e01 : m 0 1 = n 0 1 := by
      have h5 : m 0 1 • x = n 0 1 • x := by rw [← hc01, ← hc01, hmn]
      exact smul_left_injective ℂ hx0 h5
    have e10 : m 1 0 = n 1 0 := by
      have h5 : m 1 0 • y = n 1 0 • y := by rw [← hc10, ← hc10, hmn]
      exact smul_left_injective ℂ hy0 h5
    have e11 : m 1 1 = n 1 1 := by
      have h5 : m 1 1 • q = n 1 1 • q := by rw [← hc11, ← hc11, hmn]
      exact smul_left_injective ℂ hq0 h5
    ext i j
    fin_cases i <;> fin_cases j
    · exact e00
    · exact e01
    · exact e10
    · exact e11
  have hgsurj : Function.Surjective g := by
    intro a
    obtain ⟨c00, h00⟩ := hpAp (p * a * p) (by rw [← mul_assoc, ← mul_assoc, hpp])
      (by rw [mul_assoc, hpp])
    obtain ⟨c11, h11⟩ := hqAq (q * a * q) (by rw [← mul_assoc, ← mul_assoc, hqq])
      (by rw [mul_assoc, hqq])
    obtain ⟨c01, hβ⟩ := hpAp (p * a * y) (by rw [← mul_assoc, ← mul_assoc, hpp])
      (by rw [mul_assoc, hyp])
    obtain ⟨c10, hγ⟩ := hpAp (x * a * p) (by rw [← mul_assoc, ← mul_assoc, hpx])
      (by rw [mul_assoc, hpp])
    have h01 : p * a * q = c01 • x := by
      calc p * a * q = p * a * y * x := by rw [mul_assoc (p * a), hxx']
        _ = c01 • x := by rw [hβ, smul_mul_assoc, hpx]
    have h10 : q * a * p = c10 • y := by
      calc q * a * p = y * (x * a * p) := by rw [← mul_assoc, ← mul_assoc, hxx']
        _ = c10 • y := by rw [hγ, mul_smul_comm, hyp]
    have hdec : p * a * p + p * a * q + q * a * p + q * a * q = a := by
      rw [hq]
      noncomm_ring
    obtain ⟨m, hm00, hm01, hm10, hm11⟩ : ∃ m : Matrix (Fin 2) (Fin 2) ℂ,
        m 0 0 = c00 ∧ m 0 1 = c01 ∧ m 1 0 = c10 ∧ m 1 1 = c11 :=
      ⟨Matrix.of ![![c00, c01], ![c10, c11]], rfl, rfl, rfl, rfl⟩
    refine ⟨m, ?_⟩
    rw [hgv, hm00, hm01, hm10, hm11, ← h00, ← h01, ← h10, ← h11]
    exact hdec
  have hbij : Function.Bijective g := ⟨hginj, hgsurj⟩
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃ A := Equiv.ofBijective g hbij
  have hes : ∀ a : A, g (e.symm a) = a := fun a => e.apply_symm_apply a
  let f : NonUnitalStarAlgHom ℂ A (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := e.symm
      map_smul' := by
        intro c a
        apply hginj
        show g (e.symm (c • a)) = g (c • e.symm a)
        rw [hgsmul, hes, hes]
      map_zero' := by
        apply hginj
        show g (e.symm 0) = g 0
        rw [hes, hgv]
        simp only [Matrix.zero_apply, zero_smul, add_zero]
      map_add' := by
        intro a b
        apply hginj
        show g (e.symm (a + b)) = g (e.symm a + e.symm b)
        rw [hgadd, hes, hes, hes]
      map_mul' := by
        intro a b
        apply hginj
        show g (e.symm (a * b)) = g (e.symm a * e.symm b)
        rw [hgmul, hes, hes, hes]
      map_star' := by
        intro a
        apply hginj
        show g (e.symm (star a)) = g (star (e.symm a))
        rw [hgstar, hes, hes] }
  exact ⟨f, e.symm.bijective⟩

-- ===== MODULE M7 (x x* = c p with x p = 0 and x nonzero forces c real and positive)
theorem p280_M7 {A : Type*} [CStarAlgebra A] (p x : A) (hsa : IsSelfAdjoint p)
    (hpp : p * p = p) (hxp : x * p = 0) (hx : x ≠ 0) (c : ℂ) (hc : x * star x = c • p) :
    ∃ r : ℝ, 0 < r ∧ c = (r : ℂ) := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, smul_zero] at hc
    exact hx ((CStarRing.mul_star_self_eq_zero_iff x).1 hc)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    exact hx ((CStarRing.mul_star_self_eq_zero_iff x).1 hc)
  have hps : p * star x = 0 := by
    have h5 := congrArg star hxp
    rwa [star_mul, hsa.star_eq, star_zero] at h5
  have hreal : star c = c := by
    have h5 := congrArg star hc
    rw [star_mul, star_star, star_smul, hsa.star_eq, hc] at h5
    exact (smul_left_injective ℂ hp0 h5).symm
  have him : c.im = 0 := Complex.conj_eq_iff_im.1 hreal
  have hcr : c = (c.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨c.re, ?_, hcr⟩
  by_contra hneg
  have hle : c.re ≤ 0 := not_lt.1 hneg
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (-c.re) := ⟨_, rfl⟩
  have hss : s * s = -c.re := by
    rw [hs]
    exact Real.mul_self_sqrt (by linarith)
  have hI : star (Complex.I * (s : ℂ)) = -(Complex.I * (s : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hcoef : c + Complex.I * (s : ℂ) * -(Complex.I * (s : ℂ)) = 0 := by
    have h5 : Complex.I * (s : ℂ) * -(Complex.I * (s : ℂ)) = ((s * s : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(s : ℂ) * (s : ℂ)) * Complex.I_sq
    rw [h5, hss]
    apply Complex.ext <;> simp [him]
  have hw : star (star x + (Complex.I * (s : ℂ)) • p) * (star x + (Complex.I * (s : ℂ)) • p)
      = 0 := by
    rw [star_add, star_star, star_smul, hsa.star_eq, hI]
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hc, hxp, hps, hpp,
      smul_zero, add_zero, zero_add]
    rw [← add_smul, hcoef, zero_smul]
  have hw0 := (CStarRing.star_mul_self_eq_zero_iff _).1 hw
  have h6 : p * (star x + (Complex.I * (s : ℂ)) • p) = 0 := by rw [hw0, mul_zero]
  rw [mul_add, hps, zero_add, mul_smul_comm, hpp] at h6
  rcases smul_eq_zero.1 h6 with h | h
  · have hs0 : s = 0 := by
      rcases mul_eq_zero.1 h with h7 | h7
      · exact absurd h7 Complex.I_ne_zero
      · exact_mod_cast h7
    rw [hs0, mul_zero] at hss
    apply hc0
    rw [hcr]
    have h8 : c.re = 0 := by linarith
    rw [h8, Complex.ofReal_zero]
  · exact hp0 h

-- ===== MODULE M0 (assembly)
theorem p280_key {A : Type*} [CStarAlgebra A] (P : Set A)
    (hP : ∀ q : A, q ∈ P ↔ (IsSelfAdjoint q ∧ q * q = q ∧ q ≠ 0 ∧
      ¬ (∀ a : A, q * a = a ∧ a * q = a)))
    (hne : P.Nonempty) (hc : IsCompact P) (hconn : IsConnected P) :
    ∃ f : NonUnitalStarAlgHom ℂ A (Matrix (Fin 2) (Fin 2) ℂ), Function.Bijective f := by
  have hP' : ∀ q : A, q ∈ P ↔ (IsSelfAdjoint q ∧ q * q = q ∧ q ≠ 0 ∧ q ≠ 1) := by
    intro q
    rw [hP q]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun h => h4 ?_⟩
      intro a
      rw [h, one_mul, mul_one]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun h => h4 ?_⟩
      have h5 := (h 1).1
      rwa [mul_one] at h5
  obtain ⟨p, hpP⟩ := hne
  obtain ⟨hsa, hpp, hp0, hp1⟩ := (hP' p).1 hpP
  have hsa' : IsSelfAdjoint (1 - p) := by
    show star (1 - p) = 1 - p
    rw [star_sub, star_one, hsa.star_eq]
  have hqq' : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hpp, sub_self, sub_zero]
  have h1pP : (1 - p) ∈ P :=
    (hP' _).2 ⟨hsa', hqq', sub_ne_zero.2 (Ne.symm hp1), fun h => hp0 (by simpa using h)⟩
  have hid : ∀ e ∈ P, e * e = e := fun e he => ((hP' e).1 he).2.1
  have hpre : IsPreconnected P := hconn.isPreconnected
  obtain ⟨z, hz⟩ := p280_M2 P hpre hid p (1 - p) hpP h1pP
  have hV : FiniteDimensional ℂ (p280_V p) := by
    refine p280_M1 p hsa P hc ?_
    intro u hu1 hu2
    have hback : p = star u * (u * p * star u) * u := by
      simp only [mul_assoc]
      rw [hu1, mul_one, ← mul_assoc, hu1, one_mul]
    refine (hP' _).2 ⟨?_, ?_, ?_, ?_⟩
    · show star (u * p * star u) = u * p * star u
      rw [star_mul, star_mul, star_star, hsa.star_eq, mul_assoc]
    · calc u * p * star u * (u * p * star u)
          = u * (p * ((star u * u) * (p * star u))) := by simp only [mul_assoc]
        _ = u * p * star u := by rw [hu1, one_mul, ← mul_assoc p p, hpp, mul_assoc]
    · intro h
      apply hp0
      rw [hback, h, mul_zero, zero_mul]
    · intro h
      apply hp1
      rw [hback, h, mul_one, hu1]
  have hfin : FiniteDimensional ℂ A := p280_M3 p hpp z hz hV
  have hmin : ∀ e ∈ P, ∀ q : A, IsSelfAdjoint q → q * q = q → e * q = q → q = 0 ∨ q = e := by
    intro e he q hq hqq heq
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    right
    obtain ⟨hesa, hee, he0, he1⟩ := (hP' e).1 he
    have hqe : q * e = q := by
      have h5 := congrArg star heq
      rwa [star_mul, hq.star_eq, hesa.star_eq] at h5
    by_contra hne
    have hq1 : q ≠ 1 := by
      intro h1
      rw [h1, mul_one] at heq
      exact he1 heq
    have hqP : q ∈ P := (hP' q).2 ⟨hq, hqq, hq0, hq1⟩
    obtain ⟨u, hu⟩ := p280_M2 P hpre hid e q he hqP
    exact hne (p280_M4 e q u hee hqq hu heq hqe)
  have hpAp := p280_M5 p hsa (hmin p hpP)
  have hqAq := p280_M5 (1 - p) hsa' (hmin (1 - p) h1pP)
  obtain ⟨x0, hx0⟩ : ∃ x0 : A, x0 = p * (z : A) := ⟨_, rfl⟩
  have hpx0 : p * x0 = x0 := by rw [hx0, ← mul_assoc, hpp]
  have hx0p : x0 * p = 0 := by
    rw [hx0, mul_assoc, ← hz, ← mul_assoc, mul_sub, mul_one, hpp, sub_self, zero_mul]
  have hx0ne : x0 ≠ 0 := by
    intro h
    apply hp0
    calc p = p * (z : A) * ((z⁻¹ : Aˣ) : A) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [← hx0, h, zero_mul]
  have hsx0 : star x0 * p = star x0 := by
    have h5 := congrArg star hpx0
    rwa [star_mul, hsa.star_eq] at h5
  obtain ⟨c, hc0⟩ := hpAp (x0 * star x0) (by rw [← mul_assoc, hpx0]) (by rw [mul_assoc, hsx0])
  obtain ⟨r, hr, hcr⟩ := p280_M7 p x0 hsa hpp hx0p hx0ne c hc0
  have hs : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 hr
  obtain ⟨x, hx⟩ : ∃ x : A, x = (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • x0 := ⟨_, rfl⟩
  have hpx : p * x = x := by rw [hx, mul_smul_comm, hpx0]
  have hxp : x * p = 0 := by rw [hx, smul_mul_assoc, hx0p, smul_zero]
  have hxx : x * star x = p := by
    have hst : star (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = (((Real.sqrt r)⁻¹ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hreal : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
      have h2 := Real.mul_self_sqrt hr.le
      calc (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r
          = (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by rw [h2]
        _ = 1 := by field_simp
    rw [hx, star_smul, smul_mul_smul_comm, hc0, hcr, smul_smul, hst, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hreal, Complex.ofReal_one, one_smul]
  have hxne : x ≠ 0 := by
    intro h
    apply hp0
    rw [← hxx, h, zero_mul]
  have hsxq : (1 - p) * star x = star x := by
    have h5 := congrArg star hxp
    rw [star_mul, hsa.star_eq, star_zero] at h5
    rw [sub_mul, one_mul, h5, sub_zero]
  have hxq : x * (1 - p) = x := by rw [mul_sub, mul_one, hxp, sub_zero]
  obtain ⟨d, hd⟩ := hqAq (star x * x) (by rw [← mul_assoc, hsxq]) (by rw [mul_assoc, hxq])
  have hd1 : d = 1 := by
    have h1 : x * (star x * x) = x := by rw [← mul_assoc, hxx, hpx]
    rw [hd, mul_smul_comm, hxq] at h1
    have h2 : (d - 1) • x = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hxne
  have hxx' : star x * x = 1 - p := by rw [hd, hd1, one_smul]
  exact p280_M6 p x hsa hpp hp0 hp1 hpx hxp hxx hxx' hpAp hqAq

end Mo378422Corrected

open OMA.S_mo_378422 Mo378422Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378422.main) := by
  rintro ⟨A, alg, h⟩
  obtain ⟨hno, hne, hc, hconn⟩ := h
  exact hno (@p280_key A alg _ (fun q => Iff.rfl) hne hc hconn)
