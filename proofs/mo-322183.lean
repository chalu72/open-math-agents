import OMAStatements.S_mo_322183

import Mathlib

/-!
# MathOverflow 322183 with smooth simplicial maps: the statement is false

Take F n (a, x) = (a, √|x|). It is simplicial because √|4^k x| = 2^k √|x|, and continuous on each line. Suppose a simplicial G,
smooth on each line, approximates F within ε = 1/2 and has the same label on the edge. Labels are constant along each line, so
the two vertices of the edge labelled 1 force h(4x) = 2h(x), where h is the real coordinate of G on vertices. Hence h(0) = 0
and h(4^(-n)) = 2^(-n) h(1). Differentiability at 0 gives |h(4^(-n))| ≤ C·4^(-n) for large n, so h(1) = 0, which contradicts
|h(1) − 1| < 1/2. Only differentiability of h at 0 is used.
-/

namespace Mo322183Corrected
open OMA.S_mo_322183

theorem p163_sqrt_scale (k : ℤ) (x : ℝ) :
    Real.sqrt |(4 : ℝ) ^ k * x| = (2 : ℝ) ^ k * Real.sqrt |x| := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_zpow]; norm_num
  rw [h4, abs_mul, abs_of_pos (mul_pos h2 h2), Real.sqrt_mul (mul_pos h2 h2).le,
    Real.sqrt_mul_self h2.le]

noncomputable def p163_F : Family := fun _ p => (p.1, Real.sqrt |p.2|)

theorem p163_F_simplicial : Simplicial p163_F := by
  intro m n u p
  exact Prod.ext rfl (p163_sqrt_scale (p.1.val (u 0)) p.2)

theorem p163_F_regular : Regular p163_F Continuous := by
  intro n a
  exact ⟨fun _ => rfl, Real.continuous_sqrt.comp continuous_abs⟩

/-- A map differentiable at the origin with `h (4 x) = 2 h x` vanishes at `1`. -/
theorem p163_no_half_scaling (h : ℝ → ℝ) (hd : DifferentiableAt ℝ h 0)
    (hs : ∀ x, h (4 * x) = 2 * h x) : h 1 = 0 := by
  have h0 : h 0 = 0 := by
    have h1 := hs 0
    rw [mul_zero] at h1
    linarith
  have hp : ∀ n : ℕ, h ((1 / 4 : ℝ) ^ n) = (1 / 2 : ℝ) ^ n * h 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]
    | succ n ih =>
      have h1 := hs ((1 / 4 : ℝ) ^ (n + 1))
      have h2 : (4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) ^ n := by
        rw [pow_succ]; ring
      rw [h2, ih] at h1
      rw [pow_succ (1 / 2 : ℝ) n]
      linarith
  obtain ⟨C, hC⟩ := hd.hasDerivAt.isBigO_sub.bound
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht2 : Filter.Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
  rw [mul_zero] at ht2
  have hle : |h 1| ≤ 0 := by
    refine ge_of_tendsto ht2 ((ht.eventually hC).mono ?_)
    intro n hn
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have h4 : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [h0, sub_zero, sub_zero, hp, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hpos, h4, abs_of_pos (mul_pos hpos hpos)] at hn
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  exact abs_nonpos_iff.mp hle

/-- The two vertices of the edge labelled `1` give the scaling relation. -/
theorem p163_scaling (G : Family) (hG : Simplicial G)
    (he : ∀ x : ℝ, (G 1 (edge, x)).1 = edge) (x : ℝ) :
    (G 0 (base, 4 * x)).2 = 2 * (G 0 (base, x)).2 := by
  have hv : ∀ j : Fin 2, (G 0 (base, (4 : ℝ) ^ (j.val : ℤ) * x)).2
      = (2 : ℝ) ^ (j.val : ℤ) * (G 1 (edge, x)).2 := by
    intro j
    have h1 := hG (m := 0) (n := 1) ⟨fun _ => j, fun _ _ _ => le_refl j⟩ (edge, x)
    have h2 : pull 4 (⟨fun _ => j, fun _ _ _ => le_refl j⟩ : Fin (0 + 1) →o Fin (1 + 1))
        ((edge, x) : Level 1) = (base, (4 : ℝ) ^ (j.val : ℤ) * x) :=
      Prod.ext (Subtype.ext (funext fun _ => sub_self _)) rfl
    rw [h2] at h1
    have h3 := congrArg Prod.snd h1
    have h4 : (G 1 (edge, x)).1.val j = (j.val : ℤ) := by rw [he x]; rfl
    rw [h3]
    change (2 : ℝ) ^ ((G 1 (edge, x)).1.val j) * (G 1 (edge, x)).2 = _
    rw [h4]
  have a0 := hv 0
  have a1 := hv 1
  have e0 : (((0 : Fin 2).val : ℕ) : ℤ) = 0 := rfl
  have e1 : (((1 : Fin 2).val : ℕ) : ℤ) = 1 := rfl
  rw [e0, zpow_zero, zpow_zero, one_mul, one_mul] at a0
  rw [e1, zpow_one, zpow_one] at a1
  rw [a1, a0]

end Mo322183Corrected

open OMA.S_mo_322183 Mo322183Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322183.main) := by
  intro H
  obtain ⟨G, hG, hR, hE, hA⟩ := H p163_F p163_F_simplicial p163_F_regular (1 / 2) (by norm_num)
  have he : ∀ x : ℝ, (G 1 (edge, x)).1 = edge := fun x => ((hR 1 edge).1 x).trans hE
  have hd : DifferentiableAt ℝ (fun x : ℝ => (G 0 (base, x)).2) 0 :=
    ((hR 0 base).2.differentiable (by simp)).differentiableAt
  have h1 : (G 0 (base, 1)).2 = 0 :=
    p163_no_half_scaling (fun x : ℝ => (G 0 (base, x)).2) hd (p163_scaling G hG he)
  have h2 := hA 1 (Or.inr rfl)
  have h3 : (p163_F 0 (base, 1)).2 = 1 := by
    change Real.sqrt |(1 : ℝ)| = 1
    rw [abs_one, Real.sqrt_one]
  rw [h1, h3] at h2
  norm_num at h2
