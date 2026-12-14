import OMAStatements.S_oeis_a185095

import Mathlib

/-!
# OEIS A185095: R_q(k) = 2^(2k) Σ_{j=1..q} cos(jπ/(2q+1))^(2k), with the two other conjectures

The denominator of the row generating function factors as ∏ (1 − λ_j x), λ_j = 4cos²(jπ/(2q+1)).
-/

namespace OeisA185095Corrected
open OMA.S_oeis_a185095 PowerSeries

noncomputable def p113_lam (q j : ℕ) : ℝ := 4 * Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1))^2

noncomputable def p113_c (q r : ℕ) : ℝ := (-1:ℝ)^r * ((2*q-r).choose r : ℕ)

noncomputable def p113_QP (q : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (q+1), Polynomial.C (p113_c q r) * Polynomial.X^r

noncomputable def p113_PP (q : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range q, Polynomial.C (((q-r:ℕ):ℝ) * p113_c q r) * Polynomial.X^r

noncomputable def p113_FP (q : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range q, (1 - Polynomial.C (p113_lam q j) * Polynomial.X)

noncomputable def p113_f (y : ℝ) (m r : ℕ) : ℝ := (-1:ℝ)^r * ((m-r).choose r : ℕ) * y^(m-2*r)

theorem p113_f_step (y : ℝ) (m r : ℕ) :
    p113_f y (m+2) (r+1) = y * p113_f y (m+1) (r+1) - p113_f y m r := by
  unfold p113_f
  rcases Nat.lt_or_ge m (2*r) with h | h
  · rw [Nat.choose_eq_zero_of_lt (show m+2-(r+1) < r+1 by omega),
      Nat.choose_eq_zero_of_lt (show m+1-(r+1) < r+1 by omega),
      Nat.choose_eq_zero_of_lt (show m-r < r by omega)]
    simp
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    rw [show 2*r+2-(r+1) = r+1 by omega, show 2*r+1-(r+1) = r by omega,
      show 2*r-r = r by omega, Nat.choose_eq_zero_of_lt (show r < r+1 by omega),
      show 2*r+2-2*(r+1) = 0 by omega, show 2*r-2*r = 0 by omega]
    simp [pow_succ]
  · obtain ⟨d, rfl⟩ : ∃ d, m = 2*r+1+d := ⟨m - (2*r+1), by omega⟩
    rw [show 2*r+1+d+2-(r+1) = (r+d+1)+1 by omega, show 2*r+1+d+1-(r+1) = r+d+1 by omega,
      show 2*r+1+d-r = r+d+1 by omega, Nat.choose_succ_succ',
      show 2*r+1+d+2-2*(r+1) = d+1 by omega, show 2*r+1+d+1-2*(r+1) = d by omega,
      show 2*r+1+d-2*r = d+1 by omega]
    push_cast
    ring

theorem p113_U_rec (y : ℝ) (m : ℕ) :
    ∑ r ∈ Finset.range (m+3), p113_f y (m+2) r =
      y * ∑ r ∈ Finset.range (m+2), p113_f y (m+1) r - ∑ r ∈ Finset.range (m+1), p113_f y m r := by
  have hz1 : p113_f y (m+1) (m+1+1) = 0 := by
    unfold p113_f; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hz2 : p113_f y m (m+1) = 0 := by
    unfold p113_f; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h0 : ∀ n, p113_f y n 0 = y^n := by intro n; simp [p113_f]
  have A1 : ∑ r ∈ Finset.range (m+3), p113_f y (m+2) r =
      ∑ r ∈ Finset.range (m+2), (y * p113_f y (m+1) (r+1) - p113_f y m r) + y^(m+2) := by
    rw [Finset.sum_range_succ', h0]; simp only [p113_f_step]
  have A2 : ∑ r ∈ Finset.range (m+2), p113_f y (m+1) r =
      ∑ r ∈ Finset.range (m+1), p113_f y (m+1) (r+1) + y^(m+1) := by
    rw [Finset.sum_range_succ', h0]
  have A3 : ∑ r ∈ Finset.range (m+2), p113_f y (m+1) (r+1) =
      ∑ r ∈ Finset.range (m+1), p113_f y (m+1) (r+1) := by
    rw [Finset.sum_range_succ, hz1, add_zero]
  have A4 : ∑ r ∈ Finset.range (m+2), p113_f y m r = ∑ r ∈ Finset.range (m+1), p113_f y m r := by
    rw [Finset.sum_range_succ, hz2, add_zero]
  rw [A1, A2, Finset.sum_sub_distrib, ← Finset.mul_sum, A3, A4]
  ring

theorem p113_cheb (m : ℕ) (t : ℝ) :
    Real.sin t * ∑ r ∈ Finset.range (m+1),
      (-1:ℝ)^r * ((m-r).choose r : ℕ) * (2*Real.cos t)^(m-2*r) = Real.sin ((m+1)*t) := by
  have key : ∀ m : ℕ, Real.sin t * ∑ r ∈ Finset.range (m+1), p113_f (2*Real.cos t) m r
      = Real.sin ((m+1)*t) ∧ Real.sin t * ∑ r ∈ Finset.range (m+2), p113_f (2*Real.cos t) (m+1) r
      = Real.sin ((m+2)*t) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [p113_f]
      · simp [p113_f, Finset.sum_range_succ, Real.sin_two_mul]; ring
    | succ n ih =>
      refine ⟨by push_cast; rw [ih.2]; ring_nf, ?_⟩
      rw [p113_U_rec, mul_sub, mul_left_comm, ih.2, ih.1]
      push_cast
      have e1 : ((n:ℝ)+1+2)*t = ((n:ℝ)+2)*t + t := by ring
      have e2 : ((n:ℝ)+1)*t = ((n:ℝ)+2)*t - t := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      ring
  exact (key m).1

theorem p113_ang_pos (q j : ℕ) : 0 < ((j:ℝ)+1)*Real.pi/(2*q+1) := by
  have := Real.pi_pos; positivity

theorem p113_ang_lt (q j : ℕ) (hj : j < q) : ((j:ℝ)+1)*Real.pi/(2*q+1) < Real.pi/2 := by
  have hN : (0:ℝ) < 2*q+1 := by positivity
  have hj' : (j:ℝ)+1 ≤ q := by exact_mod_cast hj
  rw [div_lt_iff₀ hN]
  nlinarith [Real.pi_pos]

theorem p113_root (q j : ℕ) (hj : j < q) :
    ∑ r ∈ Finset.range (q+1), p113_c q r * p113_lam q j ^ (q-r) = 0 := by
  set t := ((j:ℝ)+1)*Real.pi/(2*q+1) with ht
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (p113_ang_pos q j) (by linarith [p113_ang_lt q j hj, Real.pi_pos])
  have h := p113_cheb (2*q) t
  have hN : (2*(q:ℝ)+1) ≠ 0 := by positivity
  have h0 : Real.sin ((((2*q:ℕ):ℝ)+1)*t) = 0 := by
    rw [show (((2*q:ℕ):ℝ)+1)*t = ((j+1:ℕ):ℝ)*Real.pi by rw [ht]; push_cast; field_simp]
    exact Real.sin_nat_mul_pi _
  rw [h0] at h
  have hU := (mul_eq_zero.1 h).resolve_left hsin.ne'
  rw [show 2*q+1 = (q+1)+q by omega, Finset.sum_range_add] at hU
  rw [Finset.sum_eq_zero (s := Finset.range q) (fun i _ => by
    rw [Nat.choose_eq_zero_of_lt (show 2*q-(q+1+i) < q+1+i by omega)]; simp), add_zero] at hU
  rw [← hU]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [p113_c, p113_lam, show 2*q-2*r = 2*(q-r) by omega, pow_mul]
  congr 1
  ring

theorem p113_lam_pos (q j : ℕ) (hj : j < q) : 0 < p113_lam q j := by
  have hc : 0 < Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [p113_ang_pos q j, Real.pi_pos], p113_ang_lt q j hj⟩
  unfold p113_lam; positivity

theorem p113_lam_inj (q i j : ℕ) (hi : i < q) (hj : j < q) (h : p113_lam q i = p113_lam q j) :
    i = j := by
  have hci : 0 < Real.cos (((i:ℝ)+1)*Real.pi/(2*q+1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [p113_ang_pos q i, Real.pi_pos], p113_ang_lt q i hi⟩
  have hcj : 0 < Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [p113_ang_pos q j, Real.pi_pos], p113_ang_lt q j hj⟩
  unfold p113_lam at h
  have h2 : Real.cos (((i:ℝ)+1)*Real.pi/(2*q+1)) = Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1)) := by
    have := (pow_left_inj₀ hci.le hcj.le two_ne_zero).1 (by linarith)
    exact this
  have h3 := Real.injOn_cos ⟨(p113_ang_pos q i).le, by linarith [p113_ang_lt q i hi, Real.pi_pos]⟩
    ⟨(p113_ang_pos q j).le, by linarith [p113_ang_lt q j hj, Real.pi_pos]⟩ h2
  have hN : (2*(q:ℝ)+1) ≠ 0 := by positivity
  rw [div_left_inj' hN] at h3
  have h4 := mul_right_cancel₀ Real.pi_ne_zero h3
  exact_mod_cast (add_right_cancel h4)

theorem p113_QP_eval (q j : ℕ) (hj : j < q) : (p113_QP q).eval (1 / p113_lam q j) = 0 := by
  have hl := (p113_lam_pos q j hj).ne'
  have h := p113_root q j hj
  have e : (p113_QP q).eval (1 / p113_lam q j) * p113_lam q j ^ q =
      ∑ r ∈ Finset.range (q+1), p113_c q r * p113_lam q j ^ (q-r) := by
    rw [p113_QP, Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_sub₀ _ hl hr', one_div, inv_pow]
    ring
  rw [h] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ hl)

theorem p113_QP_eq (q : ℕ) : p113_QP q = p113_FP q := by
  rw [← sub_eq_zero]
  set s : Finset ℝ := insert 0 ((Finset.range q).image (fun j => 1 / p113_lam q j)) with hs
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s
  · intro x hx
    rw [hs, Finset.mem_insert, Finset.mem_image] at hx
    rw [Polynomial.eval_sub]
    rcases hx with rfl | ⟨j, hj, rfl⟩
    · rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, p113_QP,
        Polynomial.finset_sum_coeff, Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ => by
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]),
        Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_zero_eq_eval_zero, p113_FP,
        Polynomial.eval_prod, Finset.prod_eq_one (fun i _ => by simp)]
      simp [p113_c]
    · have hj' := Finset.mem_range.mp hj
      rw [p113_QP_eval q j hj', p113_FP, Polynomial.eval_prod, Finset.prod_eq_zero hj]
      · simp
      · simp [(p113_lam_pos q j hj').ne']
  · have hcard : s.card = q + 1 := by
      rw [hs, Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
      · intro a ha b hb hab
        have hab' : p113_lam q a = p113_lam q b := by
          have := congrArg (fun x : ℝ => 1 / x) hab
          simpa using this
        exact p113_lam_inj q a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab'
      · simp only [Finset.mem_image, not_exists, not_and]
        intro j hj h
        have := (p113_lam_pos q j (Finset.mem_range.mp hj)).ne'
        exact one_div_ne_zero this h
    rw [hcard]
    have h1 : (p113_QP q).natDegree ≤ q := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r hr
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    have h2 : (p113_FP q).natDegree ≤ q := by
      unfold p113_FP
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hb : ∀ i ∈ Finset.range q,
          (1 - Polynomial.C (p113_lam q i) * Polynomial.X).natDegree ≤ 1 := by
        intro i _; compute_degree
      calc _ ≤ ∑ i ∈ Finset.range q, 1 := Finset.sum_le_sum hb
        _ = q := by simp
    have := Polynomial.natDegree_sub_le (p113_QP q) (p113_FP q)
    omega

theorem p113_XD (c : ℝ) (r : ℕ) : Polynomial.X * Polynomial.derivative (Polynomial.C c * Polynomial.X^r) =
    Polynomial.C (c * r) * Polynomial.X^r := by
  rw [Polynomial.derivative_C_mul_X_pow]
  rcases r with _ | r
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

theorem p113_PP_QP (q : ℕ) : p113_PP q =
    Polynomial.C (q:ℝ) * p113_QP q - Polynomial.X * Polynomial.derivative (p113_QP q) := by
  rw [p113_QP, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [p113_XD]
  rw [Finset.sum_range_succ, p113_PP, ← mul_assoc, ← Polynomial.C_mul, mul_comm (q:ℝ), sub_self, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ q := (Finset.mem_range.mp hr).le
  rw [← mul_assoc, ← Polynomial.C_mul, ← sub_mul, ← Polynomial.C_sub, Nat.cast_sub hr']
  congr 2
  ring

theorem p113_PP_eq (q : ℕ) : p113_PP q =
    ∑ j ∈ Finset.range q, ∏ i ∈ (Finset.range q).erase j,
      (1 - Polynomial.C (p113_lam q i) * Polynomial.X) := by
  rw [p113_PP_QP, p113_QP_eq, p113_FP, Polynomial.derivative_prod_finset, Finset.mul_sum,
    map_natCast Polynomial.C q]
  have hq : (q : Polynomial ℝ) * ∏ j ∈ Finset.range q, (1 - Polynomial.C (p113_lam q j) * Polynomial.X) =
      ∑ a ∈ Finset.range q, ∏ j ∈ Finset.range q, (1 - Polynomial.C (p113_lam q j) * Polynomial.X) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.mul_prod_erase _ _ ha, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_C_mul_X]
  ring

theorem p113_geom (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun n => a^n) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    ring

theorem p113_coe_prod (q : ℕ) (s : Finset ℕ) :
    ((∏ i ∈ s, (1 - Polynomial.C (p113_lam q i) * Polynomial.X) : Polynomial ℝ) : PowerSeries ℝ) =
      ∏ i ∈ s, (1 - PowerSeries.C (p113_lam q i) * PowerSeries.X) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

theorem p113_coe_QP (q : ℕ) :
    ((p113_QP q : Polynomial ℝ) : PowerSeries ℝ) = ∑ r ∈ Finset.range (q+1), term q r := by
  rw [p113_QP, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, term, p113_c]

theorem p113_coe_PP (q : ℕ) : ((p113_PP q : Polynomial ℝ) : PowerSeries ℝ) =
    ∑ r ∈ Finset.range q, PowerSeries.C ((q-r:ℕ):ℝ) * term q r := by
  rw [p113_PP, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, term, p113_c, map_mul, mul_assoc]

theorem p113_row_eq (q : ℕ) :
    row q = ∑ j ∈ Finset.range q, PowerSeries.mk (fun n => p113_lam q j ^ n) := by
  have hF : ((p113_QP q : Polynomial ℝ) : PowerSeries ℝ) =
      ∏ j ∈ Finset.range q, (1 - PowerSeries.C (p113_lam q j) * PowerSeries.X) := by
    rw [p113_QP_eq, p113_FP, p113_coe_prod]
  have hP : ((p113_PP q : Polynomial ℝ) : PowerSeries ℝ) = ((p113_QP q : Polynomial ℝ) : PowerSeries ℝ) *
      ∑ j ∈ Finset.range q, PowerSeries.mk (fun n => p113_lam q j ^ n) := by
    rw [p113_PP_eq, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, p113_coe_prod, ← Finset.mul_prod_erase _ _ hj,
      mul_comm (1 - _) _, mul_assoc, p113_geom, mul_one]
  have hc : PowerSeries.constantCoeff ((p113_QP q : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
    rw [hF, map_prod, Finset.prod_eq_one (fun i _ => by simp)]
    exact one_ne_zero
  rw [row, ← p113_coe_PP, ← p113_coe_QP, hP, mul_right_comm, PowerSeries.mul_inv_cancel _ hc, one_mul]

theorem p113_R_eq (q k : ℕ) : R q k = ∑ j ∈ Finset.range q, p113_lam q j ^ k := by
  rw [R, p113_row_eq, map_sum]
  simp only [PowerSeries.coeff_mk]

theorem p113_powred (t : ℝ) (n : ℕ) :
    (2*Real.cos t)^n = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Real.cos ((2*(i:ℝ) - n) * t) := by
  have h2 : ((2*Real.cos t : ℝ) : ℂ) = Complex.exp (t*Complex.I) + Complex.exp (-(t*Complex.I)) := by
    push_cast; rw [Complex.cos, neg_mul]; ring
  have e : ((2*Real.cos t)^n : ℝ) = (((2*Real.cos t : ℝ) : ℂ)^n).re := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [e, h2, add_pow, Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    show (i:ℂ)*(t*Complex.I) + ((n-i:ℕ):ℂ)*(-(t*Complex.I)) = (((2*(i:ℝ)-n)*t : ℝ) : ℂ) * Complex.I by
      push_cast [Nat.cast_sub hi']; ring,
    mul_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem p113_dirichlet (x : ℝ) (q : ℕ) :
    2 * Real.sin x * ∑ j ∈ Finset.range q, Real.cos (2*((j:ℝ)+1)*x) =
      Real.sin ((2*q+1)*x) - Real.sin x := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [show (2*((n:ℝ)+1)+1)*x = 2*((n:ℝ)+1)*x + x by ring,
      show (2*(n:ℝ)+1)*x = 2*((n:ℝ)+1)*x - x by ring, Real.sin_add, Real.sin_sub]
    ring

theorem p113_dsum (q s : ℕ) (hs : 0 < s) (hsN : s < 2*q+1) :
    ∑ j ∈ Finset.range q, Real.cos (2*((j:ℝ)+1)*(s*Real.pi/(2*q+1))) = -1/2 := by
  have hN : (0:ℝ) < 2*q+1 := by positivity
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hx0 : 0 < (s:ℝ)*Real.pi/(2*q+1) := by have := Real.pi_pos; positivity
  have hxpi : (s:ℝ)*Real.pi/(2*q+1) < Real.pi := by
    rw [div_lt_iff₀ hN]
    have : (s:ℝ) < 2*q+1 := by exact_mod_cast hsN
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hd := p113_dirichlet ((s:ℝ)*Real.pi/(2*q+1)) q
  have h0 : Real.sin ((2*q+1)*((s:ℝ)*Real.pi/(2*q+1))) = 0 := by
    rw [show (2*(q:ℝ)+1)*((s:ℝ)*Real.pi/(2*q+1)) = (s:ℕ)*Real.pi by field_simp]
    exact Real.sin_nat_mul_pi s
  rw [h0] at hd
  set D := ∑ j ∈ Finset.range q, Real.cos (2*((j:ℝ)+1)*(s*Real.pi/(2*q+1)))
  have key : Real.sin ((s:ℝ)*Real.pi/(2*q+1)) * (2 * D + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · linarith

theorem p113_inner (q k i : ℕ) (hk : k ≤ 2*q) (hi : i ≤ 2*k) :
    ∑ j ∈ Finset.range q, Real.cos ((2*(i:ℝ) - ((2*k:ℕ):ℝ)) * (((j:ℝ)+1)*Real.pi/(2*q+1))) =
      if i = k then (q:ℝ) else -1/2 := by
  have hN : (2*(q:ℝ)+1) ≠ 0 := by positivity
  rcases lt_trichotomy i k with h | h | h
  · rw [if_neg h.ne, ← p113_dsum q (k-i) (by omega) (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.cos_neg]
    congr 1
    push_cast [Nat.cast_sub h.le]
    field_simp <;> ring
  · subst h
    rw [if_pos rfl]
    push_cast
    simp
  · rw [if_neg h.ne', ← p113_dsum q (i-k) (by omega) (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast [Nat.cast_sub h.le]
    field_simp <;> ring

theorem p113_closed (q k : ℕ) (hk : k ≤ 2*q) :
    ∑ j ∈ Finset.range q, p113_lam q j ^ k = (q + 1/2) * ((2*k).choose k : ℕ) - 2^(2*k)/2 := by
  have e1 : ∀ j, p113_lam q j ^ k = (2*Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1)))^(2*k) := by
    intro j; rw [p113_lam, pow_mul]; congr 1; ring
  simp only [e1, p113_powred]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [p113_inner q k i hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
  have hc : ∑ i ∈ Finset.range (2*k+1), ((2*k).choose i : ℝ) = 2^(2*k) := by
    exact_mod_cast Nat.sum_range_choose (2*k)
  have hs : ∀ i, ((2*k).choose i : ℝ) * (if i = k then (q:ℝ) else -1/2) =
      ((2*k).choose i : ℝ) * (-1/2) + (if i = k then ((2*k).choose i : ℝ) * (q + 1/2) else 0) := by
    intro i; split_ifs <;> ring
  simp only [hs, Finset.sum_add_distrib, ← Finset.sum_mul, hc, Finset.sum_ite_eq',
    Finset.mem_range, show k < 2*k+1 by omega, if_true]
  ring

theorem p113_conj2 (k : ℕ) : ∃ H : Polynomial ℝ,
    PowerSeries.mk (fun q => R (q+1) k) * (1-PowerSeries.X)^2 = (H : PowerSeries ℝ) := by
  set a : ℕ → ℝ := fun q => R (q+1) k with ha
  have hlin : ∀ n, k ≤ n → a n = ((n:ℝ) + 1 + 1/2) * ((2*k).choose k : ℕ) - 2^(2*k)/2 := by
    intro n hn
    simp only [ha, p113_R_eq]
    rw [p113_closed (n+1) k (by omega)]
    push_cast; ring
  refine ⟨PowerSeries.trunc (k+3) (PowerSeries.mk a * (1-PowerSeries.X)^2), ?_⟩
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e : (1 - PowerSeries.X : PowerSeries ℝ)^2 = 1 - PowerSeries.X - PowerSeries.X + PowerSeries.X^2 := by
      ring
    rw [e, mul_add, mul_sub, mul_sub, mul_one, map_add, map_sub, map_sub,
      PowerSeries.coeff_mul_X_pow, show m + 2 = (m+1) + 1 by ring, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      hlin m (by omega), hlin (m+1) (by omega), hlin (m+1+1) (by omega)]
    push_cast
    ring

noncomputable def p113_A (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if (i:ℕ)+1 = j ∨ (j:ℕ)+1 = i then 1 else 0

theorem p113_walks_cast (m k : ℕ) : ((walks m k : ℕ) : ℝ) = Matrix.trace (p113_A m ^ (2*k)) := by
  classical
  unfold walks
  rw [← Nat.coe_castRingHom, AddMonoidHom.map_trace, Matrix.map_pow]
  congr 2
  ext i j
  simp [p113_A, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]

noncomputable def p113_v (m : ℕ) (j : Fin m) : Fin m → ℝ :=
  fun i => Real.sin ((((i:ℕ):ℝ)+1) * ((((j:ℕ):ℝ)+1) * Real.pi/((m:ℝ)+1)))

noncomputable def p113_mu (m : ℕ) (j : Fin m) : ℝ :=
  2 * Real.cos ((((j:ℕ):ℝ)+1) * Real.pi/((m:ℝ)+1))

theorem p113_nbr (m : ℕ) (i : Fin m) (g : ℕ → ℝ) :
    ∑ l : Fin m, p113_A m i l * g l =
      (if (i:ℕ)+1 < m then g ((i:ℕ)+1) else 0) + (if 1 ≤ (i:ℕ) then g ((i:ℕ)-1) else 0) := by
  simp only [p113_A, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => (if (i:ℕ)+1 = l ∨ l+1 = (i:ℕ) then (1:ℝ) else 0) * g l) m]
  have e : ∀ l, (if (i:ℕ)+1 = l ∨ l+1 = (i:ℕ) then (1:ℝ) else 0) * g l =
      (if l = (i:ℕ)+1 then g l else 0) + (if l+1 = (i:ℕ) then g l else 0) := by
    intro l
    by_cases h1 : l = (i:ℕ)+1
    · rw [if_pos (Or.inl h1.symm), if_pos h1, if_neg (by omega)]; ring
    · by_cases h2 : l+1 = (i:ℕ)
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hi
    · rw [Finset.sum_eq_single ((i:ℕ)+1)]
      · rw [if_pos rfl]
      · intro b _ hb; rw [if_neg hb]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h
    · exact Finset.sum_eq_zero fun l hl => if_neg (by have := Finset.mem_range.mp hl; omega)
  · split_ifs with hi
    · rw [Finset.sum_eq_single ((i:ℕ)-1)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by have := i.2; omega)) h
    · exact Finset.sum_eq_zero fun l _ => if_neg (by omega)

theorem p113_eig (m : ℕ) (j : Fin m) :
    (p113_A m).mulVec (p113_v m j) = p113_mu m j • p113_v m j := by
  funext i
  set a := (((j:ℕ):ℝ)+1) * Real.pi/((m:ℝ)+1) with ha
  have h := p113_nbr m i (fun n : ℕ => Real.sin (((n:ℝ)+1) * a))
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  rw [show (p113_A m).mulVec (p113_v m j) i = ∑ l : Fin m, p113_A m i l * Real.sin ((((l:ℕ):ℝ)+1) * a)
    from rfl, h]
  have e1 : (if (i:ℕ)+1 < m then Real.sin (((((i:ℕ)+1:ℕ):ℝ)+1) * a) else 0) =
      Real.sin ((((i:ℕ):ℝ)+1) * a + a) := by
    split_ifs with hi
    · congr 1; push_cast; ring
    · have hc : ((i:ℕ):ℝ) + 1 = m := by
        have : (i:ℕ)+1 = m := by have := i.2; omega
        exact_mod_cast this
      rw [show (((i:ℕ):ℝ)+1) * a + a = (((j:ℕ)+1 : ℕ):ℝ) * Real.pi by
        rw [hc, ha]; field_simp; push_cast; ring]
      exact (Real.sin_nat_mul_pi _).symm
  have e2 : (if 1 ≤ (i:ℕ) then Real.sin (((((i:ℕ)-1:ℕ):ℝ)+1) * a) else 0) =
      Real.sin ((((i:ℕ):ℝ)+1) * a - a) := by
    split_ifs with hi
    · congr 1; push_cast [Nat.cast_sub hi]; ring
    · have : (i:ℕ) = 0 := by omega
      rw [this]; simp
  rw [e1, e2, Real.sin_add, Real.sin_sub, Pi.smul_apply, smul_eq_mul, p113_mu, p113_v]
  ring

theorem p113_mu_inj (m : ℕ) : Function.Injective (p113_mu m) := by
  intro j j' h
  unfold p113_mu at h
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hb : ∀ j : Fin m, (((j:ℕ):ℝ)+1) * Real.pi/((m:ℝ)+1) ∈ Set.Icc 0 Real.pi := by
    intro j
    constructor
    · have := Real.pi_pos; positivity
    · rw [div_le_iff₀ hm]
      have : ((j:ℕ):ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.2
      nlinarith [Real.pi_pos]
  have h3 := Real.injOn_cos (hb j) (hb j') (by linarith)
  rw [div_left_inj' hm.ne'] at h3
  have h4 := add_right_cancel (mul_right_cancel₀ Real.pi_ne_zero h3)
  exact Fin.ext (by exact_mod_cast h4)

theorem p113_v_ne (m : ℕ) (j : Fin m) : p113_v m j ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by have := j.2; omega⟩
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hpos : 0 < Real.sin ((((j:ℕ):ℝ)+1) * Real.pi/((m:ℝ)+1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_lt_iff₀ hm]
      have : ((j:ℕ):ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.2
      nlinarith [Real.pi_pos]
  simp only [p113_v, Pi.zero_apply, Nat.cast_zero, zero_add, one_mul] at h0
  linarith

theorem p113_trace_pow (m n : ℕ) : Matrix.trace (p113_A m ^ n) =
    ∑ j : Fin m, (2 * Real.cos ((((j:ℕ):ℝ)+1) * Real.pi/((m:ℝ)+1)))^n := by
  set V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => p113_v m j i with hV
  have hli : LinearIndependent ℝ (p113_v m) :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (p113_A m)) (p113_mu m) (p113_mu_inj m)
      (p113_v m) (fun j => by
        rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact ⟨p113_eig m j, p113_v_ne m j⟩)
  have hU : IsUnit V := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hU
  have hAV : p113_A m * V = V * Matrix.diagonal (p113_mu m) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (p113_eig m j) i
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [hV]
    simp only [Matrix.of_apply]
    rw [show ∑ l, p113_A m i l * p113_v m j l = (p113_A m).mulVec (p113_v m j) i from rfl, this]
    ring
  have hpow : ∀ n : ℕ, p113_A m ^ n * V = V * Matrix.diagonal (p113_mu m) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ n ih => rw [pow_succ, mul_assoc, hAV, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have hA : p113_A m ^ n = V * Matrix.diagonal (p113_mu m) ^ n * V⁻¹ := by
    rw [← hpow, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]
  rw [hA, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdet, one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rfl

theorem p113_refl_sum (q k : ℕ) :
    ∑ j : Fin (2*q), (2 * Real.cos ((((j:ℕ):ℝ)+1) * Real.pi/(((2*q:ℕ):ℝ)+1)))^(2*k) =
      2 * ∑ j ∈ Finset.range q, p113_lam q j ^ k := by
  have hN : (2*(q:ℝ)+1) ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 * Real.cos (((j:ℝ)+1) * Real.pi/(((2*q:ℕ):ℝ)+1)))^(2*k)),
    show 2*q = q+q by ring, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun x => (2 * Real.cos ((((q+x:ℕ):ℝ)+1) * Real.pi/(((q+q:ℕ):ℝ)+1)))^(2*k)) q,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x < q := Finset.mem_range.mp hx
  have e1 : (((q + (q-1-x) : ℕ):ℝ) + 1) = (((q+q:ℕ):ℝ)+1) - ((x:ℝ)+1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (show q + (q-1-x) + 1 + (x+1) = (q+q) + 1 by omega)
    push_cast at h ⊢
    linarith
  rw [e1, sub_mul, sub_div, mul_div_cancel_left₀ _ (by push_cast; linarith), Real.cos_pi_sub]
  have e2 : p113_lam q x ^ k = (2 * Real.cos (((x:ℝ)+1) * Real.pi/(((q+q:ℕ):ℝ)+1)))^(2*k) := by
    rw [p113_lam, pow_mul]; push_cast; congr 1; ring_nf
  rw [e2, mul_neg, Even.neg_pow ⟨k, by ring⟩]
  ring

end OeisA185095Corrected

open OMA.S_oeis_a185095 OeisA185095Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a185095.main := by
  refine ⟨fun q k _ => ?_, fun k => p113_conj2 k, fun q k _ => ?_⟩
  · rw [p113_R_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p113_lam, mul_pow, pow_mul, pow_mul]
    norm_num
  · rw [p113_walks_cast, p113_trace_pow, p113_refl_sum, p113_R_eq]
