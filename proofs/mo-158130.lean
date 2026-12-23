import OMAStatements.S_mo_158130

import Mathlib

/-!
# MathOverflow 158130 with smooth test functions and s ≠ 0

The character density satisfies χ_s(zg) = phase(z)^q · χ_s(g). Write s = iτ with τ ≠ 0 and take eigenvalues
a = exp(π/(4τ))·e^{iπ/q} and 1; there E = χ_s − χ_{−s} is nonzero. The matrix G₀ = diag(a,1)/(a+1) has trace 1 and its
discriminant lies off the branch cut. With c = conj E(G₀), Re(c·E) > 0 on a small closed ball around G₀ on which det ≠ 0.
The test function is φ(g) = c · phase(tr g)^(−q) · β(g / tr g) with β a smooth bump on that ball: it is C^∞ on GL₂(ℂ), has
the inverse central character and is supported in the scalar multiples of the ball. On the shell 1 ≤ |det g| ≤ 2 its support
is compact, both trace integrals converge, and the real part of the difference of the integrands is ≥ 0 and positive on a
nonempty open set, so the traces differ.
-/

namespace Mo158130Corrected
open OMA.S_mo_158130 MeasureTheory
open scoped Matrix.Norms.Elementwise

open MeasureTheory
open scoped Matrix.Norms.Elementwise

lemma p158_phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  unfold phase
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma p158_phase_ne {z : ℂ} (hz : z ≠ 0) : phase z ≠ 0 := by
  unfold phase
  exact div_ne_zero hz (by exact_mod_cast norm_ne_zero_iff.mpr hz)

lemma p158_eig (q : ℤ) (s : ℂ) (g : Mat₂) (a b : ℂ) (ht : g.trace = a + b)
    (hd : g.det = a * b) (hab : a * b ≠ 0) (hne : a ≠ b) :
    charDensity q s g = (inducingChar q s a b + inducingChar q s b a) *
      ((‖a * b‖ / ‖(a - b) ^ 2‖ : ℝ) : ℂ) := by
  have hD : discr g = (a - b) ^ 2 := by
    unfold discr; rw [ht, hd]; ring
  have hD0 : discr g ≠ 0 := by
    rw [hD]; exact pow_ne_zero 2 (sub_ne_zero.mpr hne)
  have h0 : ¬ (g.det = 0 ∨ discr g = 0) := by
    rw [hd]; exact fun h => h.elim hab hD0
  unfold charDensity
  rw [if_neg h0]
  have hsq : (Complex.cpow (discr g) (1 / 2)) ^ 2 = (a - b) ^ 2 := by
    have := Complex.cpow_nat_inv_pow (discr g) (n := 2) (by norm_num)
    rw [← hD]
    rw [one_div]
    exact_mod_cast this
  dsimp only
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h, ht, hD, hd, show (a + b + (a - b)) / 2 = a by ring,
      show (a + b - (a - b)) / 2 = b by ring]
  · rw [h, ht, hD, hd, show (a + b + -(a - b)) / 2 = b by ring,
      show (a + b - -(a - b)) / 2 = a by ring, add_comm (inducingChar q s b a)]

lemma p158_exists_eig (g : Mat₂) (h1 : g.det ≠ 0) (h2 : discr g ≠ 0) :
    ∃ a b : ℂ, g.trace = a + b ∧ g.det = a * b ∧ a * b ≠ 0 ∧ a ≠ b := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = discr g :=
    ⟨_, Complex.cpow_nat_inv_pow (discr g) (n := 2) (by norm_num)⟩
  have hdet : g.det = (g.trace + d) / 2 * ((g.trace - d) / 2) := by
    have : (g.trace + d) / 2 * ((g.trace - d) / 2) = (g.trace ^ 2 - d ^ 2) / 4 := by ring
    rw [this, hd]; unfold discr; ring
  refine ⟨(g.trace + d) / 2, (g.trace - d) / 2, by ring, hdet, hdet ▸ h1, fun h => h2 ?_⟩
  have : d = 0 := by linear_combination h
  rw [← hd, this]; ring

lemma p158_ind_smul (q : ℤ) (s z a b : ℂ) (hz : z ≠ 0) :
    inducingChar q s (z * a) (z * b) = phase z ^ q * inducingChar q s a b := by
  unfold inducingChar
  rw [norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hz), p158_phase_mul,
    mul_zpow]
  ring

lemma p158_trace_smul (z : ℂ) (g : Mat₂) : (z • g).trace = z * g.trace := by
  rw [Matrix.trace_smul, smul_eq_mul]

lemma p158_det_smul (z : ℂ) (g : Mat₂) : (z • g).det = z ^ 2 * g.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

lemma p158_discr_smul (z : ℂ) (g : Mat₂) : discr (z • g) = z ^ 2 * discr g := by
  unfold discr; rw [p158_trace_smul, p158_det_smul]; ring

lemma p158_dens_smul (q : ℤ) (s z : ℂ) (g : Mat₂) (hz : z ≠ 0) :
    charDensity q s (z • g) = phase z ^ q * charDensity q s g := by
  by_cases h : g.det = 0 ∨ discr g = 0
  · have h' : (z • g).det = 0 ∨ discr (z • g) = 0 := by
      rw [p158_det_smul, p158_discr_smul]
      exact h.imp (fun h => by rw [h, mul_zero]) (fun h => by rw [h, mul_zero])
    unfold charDensity
    rw [if_pos h, if_pos h', mul_zero]
  · obtain ⟨h1, h2⟩ := not_or.mp h
    obtain ⟨a, b, ht, hd, hab, hne⟩ := p158_exists_eig g h1 h2
    have hz2 : ‖z ^ 2‖ ≠ 0 := norm_ne_zero_iff.mpr (pow_ne_zero 2 hz)
    rw [p158_eig q s g a b ht hd hab hne,
      p158_eig q s (z • g) (z * a) (z * b) (by rw [p158_trace_smul, ht]; ring)
        (by rw [p158_det_smul, hd]; ring)
        (by rw [show z * a * (z * b) = z ^ 2 * (a * b) by ring]
            exact mul_ne_zero (pow_ne_zero 2 hz) hab)
        (fun h => hne (mul_left_cancel₀ hz h)),
      p158_ind_smul q s z a b hz, p158_ind_smul q s z b a hz,
      show z * a * (z * b) = z ^ 2 * (a * b) by ring,
      show (z * a - z * b) ^ 2 = z ^ 2 * (a - b) ^ 2 by ring,
      norm_mul (z ^ 2) (a * b), norm_mul (z ^ 2) ((a - b) ^ 2), mul_div_mul_left _ _ hz2]
    ring

lemma p158_phase_cont {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) phase z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h2 := contDiffAt_id.mul (h1.inv (by exact_mod_cast norm_ne_zero_iff.mpr hz))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp only [phase, div_eq_mul_inv, id, Pi.inv_apply]

lemma p158_phase_zpow {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => phase w ^ n) z := by
  have h := p158_phase_cont hz
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (h.pow (n + 1)).inv (pow_ne_zero _ (p158_phase_ne hz))

lemma p158_tr_cont : Continuous (fun g : Mat₂ => g.trace) := Continuous.matrix_trace continuous_id

lemma p158_det_cont : Continuous (fun g : Mat₂ => g.det) := Continuous.matrix_det continuous_id

lemma p158_discr_cont : Continuous (fun g : Mat₂ => discr g) := by
  unfold discr
  exact (p158_tr_cont.pow 2).sub (continuous_const.mul p158_det_cont)

lemma p158_dens_cont (q : ℤ) (s : ℂ) (g : Mat₂) (h1 : g.det ≠ 0)
    (h2 : discr g ∈ Complex.slitPlane) : ContinuousAt (charDensity q s) g := by
  have hD0 : discr g ≠ 0 := Complex.slitPlane_ne_zero h2
  have hev : ∀ᶠ x : Mat₂ in nhds g, ¬ (x.det = 0 ∨ discr x = 0) := by
    filter_upwards [p158_det_cont.continuousAt.eventually_ne h1,
      p158_discr_cont.continuousAt.eventually_ne hD0] with x hx hy
    exact fun h => h.elim hx hy
  have hd : ContinuousAt (fun x : Mat₂ => Complex.cpow (discr x) (1 / 2)) g :=
    p158_discr_cont.continuousAt.cpow continuousAt_const h2
  have ht := p158_tr_cont.continuousAt (x := g)
  have ha := (ht.add hd).div_const 2
  have hb := (ht.sub hd).div_const 2
  have hsq : (Complex.cpow (discr g) (1 / 2)) ^ 2 = discr g := by
    have := Complex.cpow_nat_inv_pow (discr g) (n := 2) (by norm_num)
    rw [one_div]
    exact_mod_cast this
  have hab : (g.trace + Complex.cpow (discr g) (1 / 2)) / 2 *
      ((g.trace - Complex.cpow (discr g) (1 / 2)) / 2) ≠ 0 := by
    have : (g.trace + Complex.cpow (discr g) (1 / 2)) / 2 *
      ((g.trace - Complex.cpow (discr g) (1 / 2)) / 2) =
        (g.trace ^ 2 - Complex.cpow (discr g) (1 / 2) ^ 2) / 4 := by ring
    rw [this, hsq]
    have : (g.trace ^ 2 - discr g) / 4 = g.det := by unfold discr; ring
    rw [this]; exact h1
  have key : ∀ u v : Mat₂ → ℂ, ContinuousAt u g → ContinuousAt v g → u g ≠ 0 → v g ≠ 0 →
      ContinuousAt (fun x => inducingChar q s (u x) (v x)) g := by
    intro u v hu hv hu0 hv0
    have hp : ContinuousAt (fun x => phase (u x) ^ q) g :=
      ContinuousAt.comp (f := u) (g := fun w => phase w ^ q) (p158_phase_zpow hu0 q).continuousAt hu
    have hr : ContinuousAt (fun x => (((‖u x‖ / ‖v x‖) ^ (2 : ℕ) : ℝ) : ℂ)) g :=
      Complex.continuous_ofReal.continuousAt.comp
        ((hu.norm.div hv.norm (norm_ne_zero_iff.mpr hv0)).pow 2)
    refine ContinuousAt.mul (hr.cpow continuousAt_const ?_) hp
    exact Complex.ofReal_mem_slitPlane.mpr
      (pow_pos (div_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)) 2)
  have hmain := ((key _ _ ha hb (left_ne_zero_of_mul hab) (right_ne_zero_of_mul hab)).add
    (key _ _ hb ha (right_ne_zero_of_mul hab) (left_ne_zero_of_mul hab))).mul
    (Complex.continuous_ofReal.continuousAt.comp
      ((p158_det_cont.continuousAt (x := g)).norm.div (p158_discr_cont.continuousAt (x := g)).norm
        (norm_ne_zero_iff.mpr hD0)))
  refine hmain.congr ?_
  filter_upwards [hev] with x hx
  unfold charDensity
  rw [if_neg hx]
  rfl

lemma p158_sq_slit (w : ℂ) (hw : w.re ≠ 0) : w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, pow_two, Complex.mul_re, Complex.mul_im]
  by_cases hi : w.im = 0
  · left; rw [hi]; have := mul_self_pos.mpr hw; linarith
  · right
    intro h
    exact (mul_ne_zero hw hi) (by linarith)

/-- A normalised diagonal matrix at which the two characters differ. -/
lemma p158_base (q : ℤ) (s : ℂ) (hq : q ≠ 0) (hs : s ≠ 0) (hre : s.re = 0) :
    ∃ G : Mat₂, G.trace = 1 ∧ G.det ≠ 0 ∧ discr G ∈ Complex.slitPlane ∧
      charDensity q s G - charDensity q (-s) G ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, s = (t : ℂ) * Complex.I :=
    ⟨s.im, by apply Complex.ext <;> simp [hre]⟩
  have ht0 : t ≠ 0 := by
    rintro rfl; exact hs (by rw [ht]; simp)
  have hpi := Real.pi_pos
  set e : ℝ := Real.pi / (4 * t) with he
  have he0 : e ≠ 0 := div_ne_zero hpi.ne' (mul_ne_zero four_ne_zero ht0)
  set ρ : ℝ := Real.exp e with hρ
  have hρ0 : 0 < ρ := Real.exp_pos e
  have hρ1 : ρ ≠ 1 := fun h => he0 (Real.exp_eq_one_iff e |>.mp h)
  set u : ℂ := Complex.exp (((Real.pi / q : ℝ) : ℂ) * Complex.I) with hu
  have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huq : u ^ q = -1 := by
    rw [hu, ← Complex.exp_int_mul, ← Complex.exp_pi_mul_I]
    congr 1
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
  set a : ℂ := (ρ : ℂ) * u with ha
  have han : ‖a‖ = ρ := by
    rw [ha, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [han]; exact hρ0.ne')
  have hap : phase a = u := by
    unfold phase
    rw [han, ha]
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    field_simp
  have h1p : phase 1 = 1 := by unfold phase; simp
  have ha1 : a - 1 ≠ 0 := fun h => hρ1 (by rw [← han, sub_eq_zero.mp h, norm_one])
  have ha2 : a + 1 ≠ 0 := fun h => hρ1 (by
    rw [← han, eq_neg_of_add_eq_zero_left h, norm_neg, norm_one])
  -- the two exponentials
  have hc1 : ∀ x : ℝ, Complex.cpow ((((Real.exp x) ^ (2 : ℕ) : ℝ)) : ℂ) s
      = Complex.exp (((2 * x * t : ℝ) : ℂ) * Complex.I) := by
    intro x
    have hne : ((((Real.exp x) ^ (2 : ℕ) : ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (Real.exp_pos x) 2).ne'
    refine (Complex.cpow_def_of_ne_zero hne s).trans ?_
    rw [← Complex.ofReal_log (pow_pos (Real.exp_pos x) 2).le, Real.log_pow, Real.log_exp, ht]
    congr 1
    push_cast
    ring
  have hc2 : ∀ x : ℝ, Complex.cpow ((((Real.exp x) ^ (2 : ℕ) : ℝ)) : ℂ) (-s)
      = Complex.exp (((-(2 * x * t) : ℝ) : ℂ) * Complex.I) := by
    intro x
    refine (Complex.cpow_neg _ s).trans ?_
    refine (congrArg (·⁻¹) (hc1 x)).trans ?_
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have h2e : 2 * e * t = Real.pi / 2 := by rw [he]; field_simp; ring
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  have hI' : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    push_cast; rw [← neg_div]; exact Complex.exp_neg_pi_div_two_mul_I
  have hr1 : ‖a‖ / ‖(1 : ℂ)‖ = Real.exp e := by rw [han, norm_one, div_one]
  have hr2 : ‖(1 : ℂ)‖ / ‖a‖ = Real.exp (-e) := by rw [han, norm_one, Real.exp_neg, one_div]
  have i1 : inducingChar q s a 1 = -Complex.I := by
    unfold inducingChar
    rw [hr1, hc1, h2e, hI, hap, huq]; ring
  have i2 : inducingChar q s 1 a = -Complex.I := by
    unfold inducingChar
    rw [hr2, hc1, show 2 * -e * t = -(Real.pi / 2) by rw [← h2e]; ring, hI', h1p, one_zpow]; ring
  have i3 : inducingChar q (-s) a 1 = Complex.I := by
    unfold inducingChar
    rw [hr1, hc2, h2e, hI', hap, huq]; ring
  have i4 : inducingChar q (-s) 1 a = Complex.I := by
    unfold inducingChar
    rw [hr2, hc2, show -(2 * -e * t) = Real.pi / 2 by rw [← h2e]; ring, hI, h1p, one_zpow]; ring
  set A : Mat₂ := !![a, 0; 0, 1] with hA
  have tA : A.trace = a + 1 := by rw [hA, Matrix.trace_fin_two_of]
  have dA : A.det = a * 1 := by rw [hA, Matrix.det_fin_two_of]; ring
  have hab : a * 1 ≠ 0 := by rwa [mul_one]
  have hne : a ≠ 1 := sub_ne_zero.mp ha1
  have hDA : discr A = (a - 1) ^ 2 := by unfold discr; rw [tA, dA]; ring
  have hz : (a + 1)⁻¹ ≠ 0 := inv_ne_zero ha2
  refine ⟨(a + 1)⁻¹ • A, ?_, ?_, ?_, ?_⟩
  · rw [p158_trace_smul, tA, inv_mul_cancel₀ ha2]
  · rw [p158_det_smul, dA]; exact mul_ne_zero (pow_ne_zero 2 hz) hab
  · rw [p158_discr_smul, hDA, ← mul_pow]
    set w : ℂ := (a + 1)⁻¹ * (a - 1) with hw
    have hwre : w.re ≠ 0 := by
      have hns : Complex.normSq (a + 1) ≠ 0 := (Complex.normSq_pos.mpr ha2).ne'
      have e1 : w.re = (ρ ^ 2 - 1) / Complex.normSq (a + 1) := by
        have : ρ ^ 2 = a.re * a.re + a.im * a.im := by
          rw [← han, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [this, hw, Complex.mul_re, Complex.inv_re, Complex.inv_im]
        simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
          Complex.one_im]
        ring
      rw [e1]
      refine div_ne_zero (fun h => ?_) hns
      have : (ρ - 1) * (ρ + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact hρ1 (by linarith)
      · linarith
    exact p158_sq_slit w hwre
  · rw [p158_dens_smul q s _ A hz, p158_dens_smul q (-s) _ A hz,
      p158_eig q s A a 1 tA dA hab hne, p158_eig q (-s) A a 1 tA dA hab hne, i1, i2, i3, i4]
    have hR : ((‖a * 1‖ / ‖(a - 1) ^ 2‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast div_ne_zero (norm_ne_zero_iff.mpr hab)
        (norm_ne_zero_iff.mpr (pow_ne_zero 2 ha1))
    have hP : phase (a + 1)⁻¹ ^ q ≠ 0 := zpow_ne_zero _ (p158_phase_ne hz)
    have : ∀ P R : ℂ, P * ((-Complex.I + -Complex.I) * R) - P * ((Complex.I + Complex.I) * R)
        = (-4 * Complex.I) * P * R := by intros; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hP) hR

/-- The test function: a bump in the normalised variable `g / tr g`. -/
noncomputable def p158_phi (q : ℤ) (c : ℂ) (β : Mat₂ → ℝ) (g : Mat₂) : ℂ :=
  c * phase g.trace ^ (-q) * ((β ((g.trace)⁻¹ • g) : ℝ) : ℂ)

lemma p158_phi_tr (q : ℤ) (hq : q ≠ 0) (c : ℂ) (β : Mat₂ → ℝ) (g : Mat₂)
    (h : g.trace = 0) : p158_phi q c β g = 0 := by
  unfold p158_phi
  rw [h, show phase 0 = 0 by unfold phase; rw [zero_div], zero_zpow _ (neg_ne_zero.mpr hq)]
  ring

lemma p158_phi_smul (q : ℤ) (c : ℂ) (β : Mat₂ → ℝ) (z : ℂ) (hz : z ≠ 0) (g : Mat₂) :
    p158_phi q c β (z • g) = phase z ^ (-q) * p158_phi q c β g := by
  unfold p158_phi
  rw [p158_trace_smul, p158_phase_mul, mul_zpow, smul_smul,
    show (z * g.trace)⁻¹ * z = g.trace⁻¹ by
      rw [mul_inv, mul_comm z⁻¹, mul_assoc, inv_mul_cancel₀ hz, mul_one]]
  ring

/-- distance to the centre in the normalised variable -/
lemma p158_dist (G₀ g : Mat₂) (h : g.trace ≠ 0) :
    ‖g - g.trace • G₀‖ = ‖g.trace‖ * dist ((g.trace)⁻¹ • g) G₀ := by
  rw [dist_eq_norm, ← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ h, one_smul]

lemma p158_dcont (G₀ : Mat₂) : Continuous (fun g : Mat₂ => ‖g - g.trace • G₀‖) :=
  (continuous_id.sub (p158_tr_cont.smul continuous_const)).norm

lemma p158_phi_far (q : ℤ) (hq : q ≠ 0) (c : ℂ) (G₀ : Mat₂) (β : ContDiffBump G₀) (g : Mat₂)
    (h : β.rOut * ‖g.trace‖ ≤ ‖g - g.trace • G₀‖) : p158_phi q c β g = 0 := by
  by_cases h0 : g.trace = 0
  · exact p158_phi_tr q hq c β g h0
  · rw [p158_dist G₀ g h0, mul_comm] at h
    have h' := le_of_mul_le_mul_left h (norm_pos_iff.mpr h0)
    unfold p158_phi
    rw [β.zero_of_le_dist h', Complex.ofReal_zero, mul_zero]

lemma p158_phi_smooth (q : ℤ) (hq : q ≠ 0) (c : ℂ) (G₀ : Mat₂) (β : ContDiffBump G₀) (g : Mat₂)
    (hg : g ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (p158_phi q c β) g := by
  by_cases h0 : g.trace = 0
  · have hev : ∀ᶠ x : Mat₂ in nhds g, β.rOut * ‖x.trace‖ < ‖x - x.trace • G₀‖ := by
      refine (continuous_const.mul p158_tr_cont.norm).continuousAt.eventually_lt
        (p158_dcont G₀).continuousAt ?_
      change β.rOut * ‖g.trace‖ < ‖g - g.trace • G₀‖
      rw [h0, norm_zero, mul_zero, zero_smul, sub_zero]
      exact norm_pos_iff.mpr hg
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    exact p158_phi_far q hq c G₀ β x hx.le
  · have htr : ContDiff ℝ (⊤ : ℕ∞) (fun x : Mat₂ => x.trace) :=
      (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).contDiff
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Mat₂ => phase x.trace ^ (-q)) g :=
      ContDiffAt.comp (f := fun x : Mat₂ => x.trace) (g := fun w => phase w ^ (-q)) g
        (p158_phase_zpow h0 (-q)) htr.contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Mat₂ => (x.trace)⁻¹ • x) g :=
      (htr.contDiffAt.inv h0).smul contDiffAt_id
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Mat₂ => ((β ((x.trace)⁻¹ • x) : ℝ) : ℂ)) g :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp g (β.contDiff.contDiffAt.comp g h2)
    exact (contDiffAt_const.mul h1).mul h3

/-- the part of the determinant shell that supports the integrands -/
def p158_S (G₀ : Mat₂) (r : ℝ) : Set Mat₂ :=
  {g | ‖g.det‖ ∈ Set.Icc (1 : ℝ) 2 ∧ ‖g - g.trace • G₀‖ ≤ r * ‖g.trace‖}

lemma p158_S_tr (G₀ : Mat₂) (r : ℝ) (g : Mat₂) (h : g ∈ p158_S G₀ r) : g.trace ≠ 0 := by
  intro h0
  have h2 := h.2
  rw [h0, norm_zero, mul_zero, zero_smul, sub_zero] at h2
  have hg : g = 0 := norm_le_zero_iff.mp h2
  have h1 := h.1.1
  rw [hg, Matrix.det_zero, norm_zero] at h1
  linarith

lemma p158_S_ball (G₀ : Mat₂) (r : ℝ) (g : Mat₂) (h : g ∈ p158_S G₀ r) :
    (g.trace)⁻¹ • g ∈ Metric.closedBall G₀ r := by
  have h0 := p158_S_tr G₀ r g h
  have h2 := h.2
  rw [p158_dist G₀ g h0, mul_comm r] at h2
  exact Metric.mem_closedBall.mpr (le_of_mul_le_mul_left h2 (norm_pos_iff.mpr h0))

lemma p158_S_compact (G₀ : Mat₂) (r : ℝ)
    (hdet : ∀ G ∈ Metric.closedBall G₀ r, G.det ≠ 0) : IsCompact (p158_S G₀ r) := by
  have hclosed : IsClosed (p158_S G₀ r) :=
    (isClosed_Icc.preimage p158_det_cont.norm).inter
      (isClosed_le (p158_dcont G₀) (continuous_const.mul p158_tr_cont.norm))
  have hB : IsCompact (Metric.closedBall G₀ r) := isCompact_closedBall G₀ r
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (f := fun G : Mat₂ => (G.det)⁻¹)
    (p158_det_cont.continuousOn.inv₀ hdet)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (f := fun G : Mat₂ => G) continuousOn_id
  have hcomp : IsCompact ((fun p : ℂ × Mat₂ => p.1 • p.2) ''
      (Metric.closedBall (0 : ℂ) (2 * C + 1) ×ˢ Metric.closedBall G₀ r)) :=
    ((isCompact_closedBall _ _).prod hB).image (continuous_fst.smul continuous_snd)
  refine hcomp.of_isClosed_subset hclosed fun g hg => ?_
  have h0 := p158_S_tr G₀ r g hg
  have hb := p158_S_ball G₀ r g hg
  refine ⟨(g.trace, (g.trace)⁻¹ • g), ⟨?_, hb⟩, ?_⟩
  · have h1 := hC _ hb
    have hd := hg.1
    have hgd : g.det ≠ 0 := by
      intro h; rw [h, norm_zero] at hd; linarith [hd.1]
    simp only [p158_det_smul] at h1
    have e : ((g.trace)⁻¹ ^ 2 * g.det)⁻¹ = g.trace ^ 2 * (g.det)⁻¹ := by
      rw [mul_inv, inv_pow, inv_inv]
    rw [e, norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv,
      div_le_iff₀ (norm_pos_iff.mpr hgd)] at h1
    have hC0 : 0 ≤ C := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.mp hneg) (norm_pos_iff.mpr hgd)
      linarith [sq_nonneg ‖g.trace‖]
    have h3 : ‖g.trace‖ ^ 2 ≤ 2 * C := by nlinarith [hd.2]
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖g.trace‖ - 1)]
  · simp only [smul_smul, mul_inv_cancel₀ h0, one_smul]

lemma p158_shell_meas : MeasurableSet (α := Fin 2 → Fin 2 → ℂ)
    {g : Fin 2 → Fin 2 → ℂ | ‖Matrix.det g‖ ∈ Set.Icc (1 : ℝ) 2} :=
  IsClosed.measurableSet (α := Fin 2 → Fin 2 → ℂ)
    (isClosed_Icc.preimage (p158_det_cont.norm))

lemma p158_integrable (q : ℤ) (hq : q ≠ 0) (s c : ℂ) (G₀ : Mat₂) (β : ContDiffBump G₀)
    (hdet : ∀ G ∈ Metric.closedBall G₀ β.rOut, G.det ≠ 0)
    (hsl : ∀ G ∈ Metric.closedBall G₀ β.rOut, discr G ∈ Complex.slitPlane) :
    IntegrableOn (fun g : Fin 2 → Fin 2 → ℂ =>
      p158_phi q c β g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ))
      {g : Fin 2 → Fin 2 → ℂ | ‖Matrix.det g‖ ∈ Set.Icc (1 : ℝ) 2} volume := by
  have hcpt := p158_S_compact G₀ β.rOut hdet
  have hcont : ContinuousOn (fun g : Mat₂ =>
      p158_phi q c β g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ))
      (p158_S G₀ β.rOut) := by
    intro g hg
    have h0 := p158_S_tr G₀ _ g hg
    have hb := p158_S_ball G₀ _ g hg
    have hgd : ‖g.det‖ ≠ 0 := by
      intro h; have := hg.1.1; rw [h] at this; linarith
    have hg0 : g ≠ 0 := by
      rintro rfl; exact h0 (Matrix.trace_zero _ _)
    refine ContinuousAt.continuousWithinAt ?_
    refine ((p158_phi_smooth q hq c G₀ β g hg0).continuousAt.mul ?_).div
      ((Complex.continuous_ofReal.continuousAt.comp p158_det_cont.norm.continuousAt).pow 4)
      (pow_ne_zero 4 (by exact_mod_cast hgd))
    have hF : ContinuousAt (fun x : Mat₂ => phase x.trace ^ q *
        charDensity q s ((x.trace)⁻¹ • x)) g := by
      refine ContinuousAt.mul ?_ ?_
      · exact ContinuousAt.comp (f := fun x : Mat₂ => x.trace) (g := fun w => phase w ^ q)
          (p158_phase_zpow h0 q).continuousAt p158_tr_cont.continuousAt
      · exact ContinuousAt.comp (f := fun x : Mat₂ => (x.trace)⁻¹ • x) (g := charDensity q s)
          (p158_dens_cont q s _ (hdet _ hb) (hsl _ hb))
          ((p158_tr_cont.continuousAt.inv₀ h0).smul continuousAt_id)
    refine hF.congr ?_
    filter_upwards [p158_tr_cont.continuousAt.eventually_ne h0] with x hx
    rw [← p158_dens_smul q s _ _ hx, smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hS : IntegrableOn (α := Fin 2 → Fin 2 → ℂ) (fun g : Fin 2 → Fin 2 → ℂ =>
      p158_phi q c β g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ))
      (p158_S G₀ β.rOut) volume := ContinuousOn.integrableOn_compact (X := Fin 2 → Fin 2 → ℂ) hcpt hcont
  refine hS.of_forall_sdiff_eq_zero p158_shell_meas fun g hg => ?_
  have hz : p158_phi q c β g = 0 := by
    refine p158_phi_far q hq c G₀ β g ?_
    by_contra h
    exact hg.2 ⟨hg.1, (not_le.mp h).le⟩
  change p158_phi q c β g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ) = 0
  rw [hz, zero_mul, zero_div]

/-- pointwise formula for the difference of the integrands -/
lemma p158_diff (q : ℤ) (s c : ℂ) (β : Mat₂ → ℝ) (g : Mat₂) (h0 : g.trace ≠ 0) :
    p158_phi q c β g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ) -
      p158_phi q c β g * charDensity q (-s) g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ) =
    ((β ((g.trace)⁻¹ • g) / ‖g.det‖ ^ 4 : ℝ) : ℂ) *
      (c * (charDensity q s ((g.trace)⁻¹ • g) - charDensity q (-s) ((g.trace)⁻¹ • g))) := by
  have key : ∀ s' : ℂ, charDensity q s' g =
      phase g.trace ^ q * charDensity q s' ((g.trace)⁻¹ • g) := by
    intro s'
    rw [← p158_dens_smul q s' _ _ h0, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hp : phase g.trace ^ (-q) * phase g.trace ^ q = 1 := by
    rw [← zpow_add₀ (p158_phase_ne h0), neg_add_cancel, zpow_zero]
  rw [key s, key (-s)]
  unfold p158_phi
  push_cast
  generalize charDensity q s ((g.trace)⁻¹ • g) = X
  generalize charDensity q (-s) ((g.trace)⁻¹ • g) = Y
  generalize ((β ((g.trace)⁻¹ • g) : ℝ) : ℂ) = B
  linear_combination (c * B * (X - Y) / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ)) * hp

lemma p158_open_pos :
    (volume : Measure (Fin 2 → Fin 2 → ℂ)).IsOpenPosMeasure := by
  have h1 : (volume : Measure ℂ).IsOpenPosMeasure := inferInstance
  have h2 : (volume : Measure (Fin 2 → ℂ)).IsOpenPosMeasure :=
    MeasureTheory.Measure.pi.isOpenPosMeasure _
  exact MeasureTheory.Measure.pi.isOpenPosMeasure _

end Mo158130Corrected

open scoped Matrix.Norms.Elementwise in
open OMA.S_mo_158130 Mo158130Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_158130.main := by
  intro q s hq hs hre
  obtain ⟨G₀, htr, hdet, hsl, hE⟩ := p158_base q s hq hs hre
  set E : Mat₂ → ℂ := fun G => charDensity q s G - charDensity q (-s) G with hEdef
  set c : ℂ := (starRingEnd ℂ) (E G₀) with hc
  have hEc : ContinuousAt (fun G => (c * E G).re) G₀ :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      ((p158_dens_cont q s G₀ hdet hsl).sub (p158_dens_cont q (-s) G₀ hdet hsl)))
  have hpos0 : 0 < (c * E G₀).re := by
    rw [hc, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hE
  have hev : ∀ᶠ G : Mat₂ in nhds G₀,
      G.det ≠ 0 ∧ discr G ∈ Complex.slitPlane ∧ 0 < (c * E G).re := by
    filter_upwards [p158_det_cont.continuousAt.eventually_ne hdet,
      p158_discr_cont.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hsl),
      hEc.eventually (lt_mem_nhds hpos0)] with G h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev
  let β : ContDiffBump G₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβr : β.rOut = r := rfl
  have hB1 : ∀ G ∈ Metric.closedBall G₀ β.rOut, G.det ≠ 0 := fun G hG => (hball hG).1
  have hB2 : ∀ G ∈ Metric.closedBall G₀ β.rOut, discr G ∈ Complex.slitPlane :=
    fun G hG => (hball hG).2.1
  refine ⟨p158_phi q c β, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    refine (p158_phi_smooth q hq c G₀ β g ?_).contDiffWithinAt
    rintro rfl
    exact hg (Matrix.det_zero)
  · intro z g hz _
    exact p158_phi_smul q c β z hz g
  · refine ⟨Metric.closedBall G₀ β.rOut, isCompact_closedBall _ _, hB1, fun g _ hφ => ?_⟩
    have h0 : g.trace ≠ 0 := fun h => hφ (p158_phi_tr q hq c β g h)
    refine ⟨g.trace, h0, (g.trace)⁻¹ • g, ?_, ?_⟩
    · by_contra hout
      refine hφ (p158_phi_far q hq c G₀ β g ?_)
      rw [p158_dist G₀ g h0, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (not_le.mp fun h => hout (Metric.mem_closedBall.mpr h)).le (norm_nonneg _)
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  · intro heq
    have I1 := p158_integrable q hq s c G₀ β hB1 hB2
    have I2 := p158_integrable q hq (-s) c G₀ β hB1 hB2
    have hzero := sub_eq_zero.mpr heq
    unfold principalTrace at hzero
    dsimp only at hzero
    rw [← integral_sub I1 I2] at hzero
    have hre0 := congrArg Complex.re hzero
    have I3 := I1.sub I2
    have hre1 := integral_re I3
    set F : (Fin 2 → Fin 2 → ℂ) → ℝ := fun g =>
      (p158_phi q c β g * charDensity q s g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ) -
      p158_phi q c β g * charDensity q (-s) g / (‖Matrix.det g‖ : ℂ) ^ (4 : ℕ)).re with hF
    have hFint : ∫ g in {g : Fin 2 → Fin 2 → ℂ | ‖Matrix.det g‖ ∈ Set.Icc (1 : ℝ) 2}, F g
        = 0 := hre1.trans hre0
    have hFi : IntegrableOn F
        {g : Fin 2 → Fin 2 → ℂ | ‖Matrix.det g‖ ∈ Set.Icc (1 : ℝ) 2} volume := I3.re
    have hform : ∀ g : Mat₂, g.trace ≠ 0 → F g =
        β ((g.trace)⁻¹ • g) / ‖g.det‖ ^ 4 * (c * E ((g.trace)⁻¹ • g)).re := by
      intro g h0
      exact (congrArg Complex.re (p158_diff q s c β g h0)).trans (Complex.re_ofReal_mul _ _)
    have hnn : ∀ g : Mat₂, 0 ≤ F g := by
      intro g
      by_cases h0 : g.trace = 0
      · refine le_of_eq ?_
        rw [hF]
        dsimp only
        rw [p158_phi_tr q hq c β g h0, zero_mul, zero_mul, zero_div, sub_zero, Complex.zero_re]
      · rw [hform g h0]
        by_cases hin : (g.trace)⁻¹ • g ∈ Metric.closedBall G₀ β.rOut
        · exact mul_nonneg (div_nonneg β.nonneg (pow_nonneg (norm_nonneg _) 4))
            (hball hin).2.2.le
        · rw [β.zero_of_le_dist (not_le.mp fun h => hin (Metric.mem_closedBall.mpr h)).le,
            zero_div, zero_mul]
    have hpos := (setIntegral_pos_iff_support_of_nonneg_ae (X := Fin 2 → Fin 2 → ℂ)
      (Filter.Eventually.of_forall hnn) hFi).mpr ?_
    · exact absurd hFint hpos.ne'
    · let U : Set Mat₂ := {g | ‖g.det‖ ∈ Set.Ioo (1 : ℝ) 2 ∧ ‖g - g.trace • G₀‖ < r * ‖g.trace‖}
      have hUo : IsOpen U :=
        (isOpen_Ioo.preimage p158_det_cont.norm).inter
          (isOpen_lt (p158_dcont G₀) (continuous_const.mul p158_tr_cont.norm))
      have hUn : U.Nonempty := by
        have hd0 : 0 < ‖G₀.det‖ := norm_pos_iff.mpr hdet
        set t : ℝ := Real.sqrt (3 / 2 / ‖G₀.det‖) with ht
        have hq0 : 0 < 3 / 2 / ‖G₀.det‖ := by positivity
        have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
        have ht2 : t ^ 2 = 3 / 2 / ‖G₀.det‖ := Real.sq_sqrt hq0.le
        have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨(t : ℂ) • G₀, ?_, ?_⟩
        · rw [p158_det_smul, norm_mul, norm_pow, hnt, ht2, div_mul_cancel₀ _ hd0.ne']
          constructor <;> norm_num
        · rw [p158_trace_smul, htr, mul_one, sub_self, norm_zero, hnt]
          exact mul_pos hr ht0
      have hsub : U ⊆ Function.support F ∩
          {g : Fin 2 → Fin 2 → ℂ | ‖Matrix.det g‖ ∈ Set.Icc (1 : ℝ) 2} := by
        intro g hg
        have hgS : g ∈ p158_S G₀ r := ⟨Set.Ioo_subset_Icc_self hg.1, hg.2.le⟩
        have h0 := p158_S_tr G₀ r g hgS
        have hb := p158_S_ball G₀ r g hgS
        have hlt := hg.2
        rw [p158_dist G₀ g h0, mul_comm r] at hlt
        have hlt' := lt_of_mul_lt_mul_left hlt (norm_nonneg _)
        have hd : 0 < ‖g.det‖ := lt_trans one_pos hg.1.1
        refine ⟨?_, hgS.1⟩
        refine ne_of_eq_of_ne (hform g h0) ?_
        exact (mul_pos (div_pos (β.pos_of_mem_ball (Metric.mem_ball.mpr hlt')) (pow_pos hd 4))
          (hball hb).2.2).ne'
      have hop := p158_open_pos
      have hUpos : 0 < (volume : Measure (Fin 2 → Fin 2 → ℂ)) U :=
        IsOpen.measure_pos (X := Fin 2 → Fin 2 → ℂ) volume hUo hUn
      exact lt_of_lt_of_le hUpos (measure_mono hsub)
