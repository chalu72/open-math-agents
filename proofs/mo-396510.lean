import OMAStatements.S_mo_396510

import Mathlib

/-!
# Bol's identity for smooth f (MathOverflow 396510)

Write L(w) = cw + d, M(w) = (aw + b)/L(w) and g_n = L^(n−1)·(f∘M). The proof is by induction on n, simultaneously for all
points z of the open set L ≠ 0. Near such a point g_{n+1} = L·g_n, and the Leibniz rule for an affine factor gives
D^{n+1}(L·g_n) = L·D^{n+1}g_n + (n+1)c·D^n g_n. The induction hypothesis holds on a neighbourhood of z, so it can be
differentiated once, using M' = L^(−2) (this is where ad − bc = 1 enters). The two terms with (n+1)c cancel and
L^(−n−2)·(D^{n+1}f)∘M remains.
-/

namespace Mo396510Corrected
open OMA.S_mo_396510

/-- Iterated derivatives of a function that is C^∞ at a point are differentiable there. -/
theorem bolSmooth_differentiableAt_iter (g : ℝ → ℝ) (z : ℝ)
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) (n : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv n g) z := by
  have h := ContDiffWithinAt.differentiableWithinAt_iteratedDerivWithin (m := n)
    (s := Set.univ) (contDiffWithinAt_univ.mpr hg)
    (by exact_mod_cast WithTop.coe_lt_top n) (by simp)
  rw [iteratedDerivWithin_univ] at h
  exact differentiableWithinAt_univ.mp h

/-- The points where the denominator does not vanish form an open set. -/
theorem bolSmooth_eventually (c d z : ℝ) (hz : c * z + d ≠ 0) :
    ∀ᶠ w in nhds z, c * w + d ≠ 0 := by
  have h : ContinuousAt (fun w : ℝ => c * w + d) z := by fun_prop
  exact h.eventually_ne hz

theorem bolSmooth_hasDerivAt_affine (c d z : ℝ) :
    HasDerivAt (fun w : ℝ => c * w + d) c z := by
  simpa using ((hasDerivAt_id z).const_mul c).add_const d

/-- Leibniz rule for an affine factor, on the open set where that factor is nonzero. -/
theorem bolSmooth_leibniz (c d : ℝ) (g : ℝ → ℝ)
    (hg : ∀ z, c * z + d ≠ 0 → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) (n : ℕ) :
    ∀ z, c * z + d ≠ 0 →
      iteratedDeriv (n + 1) (fun w => (c * w + d) * g w) z =
        (c * z + d) * iteratedDeriv (n + 1) g z + ((n : ℝ) + 1) * c * iteratedDeriv n g z := by
  induction n with
  | zero =>
    intro z hz
    have h0 := (bolSmooth_differentiableAt_iter g z (hg z hz) 0).hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_zero] at h0
    have h1 := (bolSmooth_hasDerivAt_affine c d z).mul h0
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    refine h1.deriv.trans ?_
    rw [iteratedDeriv_zero]
    push_cast
    ring
  | succ n ih =>
    intro z hz
    have he : iteratedDeriv (n + 1) (fun w => (c * w + d) * g w) =ᶠ[nhds z]
        fun w => (c * w + d) * iteratedDeriv (n + 1) g w
          + ((n : ℝ) + 1) * c * iteratedDeriv n g w :=
      (bolSmooth_eventually c d z hz).mono fun w hw => ih w hw
    have h0 := (bolSmooth_differentiableAt_iter g z (hg z hz) n).hasDerivAt
    have h1 := (bolSmooth_differentiableAt_iter g z (hg z hz) (n + 1)).hasDerivAt
    rw [← iteratedDeriv_succ] at h0 h1
    have h2 := ((bolSmooth_hasDerivAt_affine c d z).mul h1).add
      (h0.const_mul (((n : ℝ) + 1) * c))
    rw [iteratedDeriv_succ, he.deriv_eq]
    refine h2.deriv.trans ?_
    push_cast
    ring

theorem bolSmooth_contDiffAt (a b c d : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) (z : ℝ) (hz : c * z + d ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => (c * w + d) ^ ((n : ℤ) - 1) * f ((a * w + b) / (c * w + d))) z := by
  have hL : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℝ => c * w + d) z :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  have hN : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℝ => a * w + b) z :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  have hF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : ℝ => f ((a * w + b) / (c * w + d))) z :=
    hf.contDiffAt.comp z (hN.div hL hz)
  have hP : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : ℝ => (c * w + d) ^ n * (c * w + d)⁻¹) z := (hL.pow n).mul (hL.inv hz)
  refine (hP.mul hF).congr_of_eventuallyEq ?_
  refine (bolSmooth_eventually c d z hz).mono fun w hw => ?_
  show (c * w + d) ^ ((n : ℤ) - 1) * _ = (c * w + d) ^ n * (c * w + d)⁻¹ * _
  rw [zpow_sub_one₀ hw, zpow_natCast]

theorem bolSmooth_hasDerivAt_mobius (a b c d : ℝ) (hdet : a * d - b * c = 1) (z : ℝ)
    (hz : c * z + d ≠ 0) :
    HasDerivAt (fun w : ℝ => (a * w + b) / (c * w + d)) (1 / (c * z + d) ^ 2) z := by
  have h := (bolSmooth_hasDerivAt_affine a b z).div (bolSmooth_hasDerivAt_affine c d z) hz
  have e : a * (c * z + d) - (a * z + b) * c = 1 := by linear_combination hdet
  rw [e] at h
  exact h

end Mo396510Corrected

open OMA.S_mo_396510 Mo396510Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_396510.main := by
  intro a b c d hdet f hf n
  induction n with
  | zero =>
    intro z hz
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    norm_num
  | succ n ih =>
    intro z hz
    -- g_{n+1} = L * g_n near z
    have he : (fun w => (c * w + d) ^ (((n + 1 : ℕ) : ℤ) - 1)
          * f ((a * w + b) / (c * w + d))) =ᶠ[nhds z]
        fun w => (c * w + d) * ((c * w + d) ^ ((n : ℤ) - 1)
          * f ((a * w + b) / (c * w + d))) := by
      refine (bolSmooth_eventually c d z hz).mono fun w hw => ?_
      have e : (((n + 1 : ℕ) : ℤ) - 1) = 1 + ((n : ℤ) - 1) := by push_cast; ring
      show (c * w + d) ^ (((n + 1 : ℕ) : ℤ) - 1) * _ = _
      rw [e, zpow_add₀ hw, zpow_one, mul_assoc]
    rw [he.iteratedDeriv_eq (n + 1),
      bolSmooth_leibniz c d _ (bolSmooth_contDiffAt a b c d f hf n) n z hz, ih z hz]
    -- differentiate the induction hypothesis
    have hi : iteratedDeriv n (fun w => (c * w + d) ^ ((n : ℤ) - 1)
          * f ((a * w + b) / (c * w + d))) =ᶠ[nhds z]
        fun w => (c * w + d) ^ (-(n : ℤ) - 1)
          * iteratedDeriv n f ((a * w + b) / (c * w + d)) :=
      (bolSmooth_eventually c d z hz).mono fun w hw => ih w hw
    have hD := (bolSmooth_differentiableAt_iter f ((a * z + b) / (c * z + d))
      hf.contDiffAt n).hasDerivAt
    rw [← iteratedDeriv_succ] at hD
    have hC := HasDerivAt.comp z hD (bolSmooth_hasDerivAt_mobius a b c d hdet z hz)
    have hZ := HasDerivAt.comp z (hasDerivAt_zpow (-(n : ℤ) - 1) (c * z + d) (Or.inl hz))
      (bolSmooth_hasDerivAt_affine c d z)
    have hP := (hZ.mul hC).deriv
    rw [iteratedDeriv_succ, hi.deriv_eq]
    have hP' : deriv (fun w => (c * w + d) ^ (-(n : ℤ) - 1)
          * iteratedDeriv n f ((a * w + b) / (c * w + d))) z = _ := hP
    rw [hP']
    have e1 : (c * z + d) ^ (-(n : ℤ) - 1) = (c * z + d) ^ (-(n : ℤ) - 1 - 1) * (c * z + d) := by
      rw [← zpow_add_one₀ hz]; congr 1; ring
    have e2 : (-((n + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) - 1 - 1 := by push_cast; ring
    simp only [Function.comp_apply]
    rw [e2, e1]
    push_cast
    field_simp
    ring
