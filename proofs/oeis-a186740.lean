import OMAStatements.S_oeis_a186740

import Mathlib

/-!
# OEIS A186740: the column and row generating functions (array with the sum over j = 1..q)

`T(n, q) = ∑_{j=1}^{q} c_j^n` with `c_j = 4 cos²(j π / (2q + 1))`.

Columns. `∑_s (-1)^s C(m - s, s) y^(m - 2s) · sin θ = sin ((m + 1) θ)` for `y = 2 cos θ`
(`g_sin`, from the recurrence `g_rec`), so each `c_j` is a root of
`∑_s (-1)^s C(2q - s, s) y^(q - s)` (`root`). Hence the denominator polynomial
`∑_s (-1)^s C(2q - s, s) X^s` and `∏_j (1 - c_j X)` agree at the `q + 1` points `0`, `1 / c_j`
and are equal (`Dp_eq_Rp`). With `mk (c^n) · (1 - c X) = 1` the column series times the
denominator is `∑_j ∏_{i ≠ j} (1 - c_i X) = q D - X D'`, whose coefficients are those of the
conjectured numerator (`coeff_Np`).

Rows. `(2 cos φ)^(2n) = ∑_k C(2n, k) cos ((2k - 2n) φ)` (`cos_pow`) and
`∑_{j=1}^{q} cos (2 a j π / (2q + 1)) = -1/2` for `0 < |a| ≤ q` (`sum_cos_eq`) give
`T(n, q) = C(2n, n) q - (4^n - C(2n, n)) / 2` for `q ≥ n` (`lin`), so the row series times
`(1 - X)²` has no coefficients beyond degree `n + 1`.
-/

namespace A186740Corrected
open OMA.S_oeis_a186740 PowerSeries


/-! ### The binomial sums `∑ (-1)^s C(m-s, s) y^(m-2s)` and `sin ((m+1) θ) / sin θ` -/

noncomputable def t (y : ℝ) (m s : ℕ) : ℝ := (-1) ^ s * ((m - s).choose s : ℝ) * y ^ (m - 2 * s)

noncomputable def g (y : ℝ) (m : ℕ) : ℝ := ∑ s ∈ Finset.range (m + 1), t y m s

lemma t_rec (y : ℝ) (m s : ℕ) : t y (m + 2) (s + 1) = y * t y (m + 1) (s + 1) - t y m s := by
  unfold t
  by_cases h : 2 * s + 1 ≤ m
  · obtain ⟨e, he⟩ : ∃ e, m = 2 * s + 1 + e := ⟨m - (2 * s + 1), by omega⟩
    have e1 : m + 2 - (s + 1) = (m - s) + 1 := by omega
    have e2 : m + 2 - 2 * (s + 1) = e + 1 := by omega
    have e3 : m + 1 - (s + 1) = m - s := by omega
    have e4 : m + 1 - 2 * (s + 1) = e := by omega
    have e5 : m - 2 * s = e + 1 := by omega
    rw [e1, e2, e3, e4, e5, Nat.choose_succ_succ]
    push_cast
    ring
  · by_cases h2 : m = 2 * s
    · subst h2
      have e1 : 2 * s + 2 - (s + 1) = s + 1 := by omega
      have e2 : 2 * s + 2 - 2 * (s + 1) = 0 := by omega
      have e3 : 2 * s + 1 - (s + 1) = s := by omega
      have e5 : 2 * s - s = s := by omega
      have e6 : 2 * s - 2 * s = 0 := by omega
      rw [e1, e2, e3, e5, e6, Nat.choose_self, Nat.choose_self, Nat.choose_succ_self]
      simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_mul, pow_zero, zero_sub]
      ring
    · have c1 : (m + 2 - (s + 1)).choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have c2 : (m + 1 - (s + 1)).choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have c3 : (m - s).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [c1, c2, c3]
      simp

lemma g_rec (y : ℝ) (m : ℕ) : g y (m + 2) = y * g y (m + 1) - g y m := by
  have h1 : g y (m + 2) =
      ∑ s ∈ Finset.range (m + 1), t y (m + 2) (s + 1) + t y (m + 2) (m + 1 + 1) + t y (m + 2) 0 := by
    unfold g
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h2 : g y (m + 1) = ∑ s ∈ Finset.range (m + 1), t y (m + 1) (s + 1) + t y (m + 1) 0 := by
    unfold g
    rw [Finset.sum_range_succ']
  have z : t y (m + 2) (m + 1 + 1) = 0 := by
    unfold t
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have a0 : t y (m + 2) 0 = y * t y (m + 1) 0 := by
    unfold t
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      Nat.mul_zero]
    ring
  rw [h1, h2, z, a0, Finset.sum_congr rfl (fun s _ => t_rec y m s), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  unfold g
  ring

lemma g_sin (θ : ℝ) (m : ℕ) :
    g (2 * Real.cos θ) m * Real.sin θ = Real.sin (((m : ℝ) + 1) * θ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [g, t]
  | one =>
    have : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [this, Real.sin_two_mul]
    simp [g, t, Finset.sum_range_succ]
    ring
  | more m ih1 ih2 =>
    rw [g_rec, sub_mul, mul_assoc, ih2, ih1]
    have h3 : (((m + 2 : ℕ) : ℝ) + 1) * θ = ((m : ℝ) + 2) * θ + θ := by push_cast; ring
    have h1' : ((m : ℝ) + 1) * θ = ((m : ℝ) + 2) * θ - θ := by ring
    have h2' : (((m + 1 : ℕ) : ℝ) + 1) * θ = ((m : ℝ) + 2) * θ := by push_cast; ring
    rw [h3, h1', h2', Real.sin_add, Real.sin_sub]
    ring

lemma g_even (y : ℝ) (q : ℕ) :
    g y (2 * q) =
      ∑ s ∈ Finset.range (q + 1), (-1) ^ s * ((2 * q - s).choose s : ℝ) * (y ^ 2) ^ (q - s) := by
  unfold g
  have hsub : Finset.range (q + 1) ⊆ Finset.range (2 * q + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs' := Finset.mem_range.mp hs
    unfold t
    rw [← pow_mul]
    congr 2
    omega
  · intro s hs hs'
    rw [Finset.mem_range] at hs hs'
    unfold t
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ### The angles -/

/-- `θ_j = j π / (2q + 1)`. -/
noncomputable def th (q j : ℕ) : ℝ := (j : ℝ) * Real.pi / (2 * (q : ℝ) + 1)

/-- `c_j = 4 cos² θ_j`. -/
noncomputable def c (q j : ℕ) : ℝ := (2 * Real.cos (th q j)) ^ 2

lemma th_pos {q j : ℕ} (h1 : 1 ≤ j) : 0 < th q j := by
  unfold th
  have : (1 : ℝ) ≤ j := by exact_mod_cast h1
  positivity

lemma th_lt {q j : ℕ} (h2 : j ≤ q) : th q j < Real.pi / 2 := by
  unfold th
  have hj : (j : ℝ) ≤ q := by exact_mod_cast h2
  have hq : (0 : ℝ) ≤ q := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos]

lemma cos_pos {q j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ q) : 0 < Real.cos (th q j) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [th_pos (q := q) h1, Real.pi_pos], th_lt h2⟩

lemma c_pos {q j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ q) : 0 < c q j := by
  unfold c
  have := cos_pos h1 h2
  positivity

lemma c_injOn (q : ℕ) : Set.InjOn (c q) (Finset.Icc 1 q : Set ℕ) := by
  intro i hi j hj h
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  unfold c at h
  have hci := cos_pos hi.1 hi.2
  have hcj := cos_pos hj.1 hj.2
  have h2 : 2 * Real.cos (th q i) = 2 * Real.cos (th q j) :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp h
  have h3 : Real.cos (th q i) = Real.cos (th q j) := by linarith
  have hmem : ∀ k : ℕ, 1 ≤ k → k ≤ q → th q k ∈ Set.Icc 0 Real.pi := fun k hk1 hk2 =>
    ⟨(th_pos hk1).le, by linarith [th_lt (q := q) hk2, Real.pi_pos]⟩
  have h4 := Real.injOn_cos (hmem i hi.1 hi.2) (hmem j hj.1 hj.2) h3
  unfold th at h4
  have hq : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
  field_simp at h4
  exact_mod_cast h4

/-- Each `c_j` is a root of `∑ (-1)^s C(2q-s, s) y^(q-s)`. -/
lemma root {q j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ q) :
    ∑ s ∈ Finset.range (q + 1), (-1) ^ s * ((2 * q - s).choose s : ℝ) * (c q j) ^ (q - s) = 0 := by
  have hs : 0 < Real.sin (th q j) :=
    Real.sin_pos_of_pos_of_lt_pi (th_pos h1) (by linarith [th_lt (q := q) h2, Real.pi_pos])
  have h := g_sin (th q j) (2 * q)
  have hang : (((2 * q : ℕ) : ℝ) + 1) * th q j = (j : ℝ) * Real.pi := by
    unfold th
    push_cast
    field_simp
  rw [hang, Real.sin_nat_mul_pi] at h
  have h0 : g (2 * Real.cos (th q j)) (2 * q) = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hs.ne'
  rw [g_even] at h0
  exact h0

/-! ### The denominator as a product -/

open Polynomial in
/-- The denominator polynomial `∑ (-1)^s C(2q-s, s) X^s`. -/
noncomputable def Rp (q : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (q + 1),
    Polynomial.C ((-1) ^ s * ((2 * q - s).choose s : ℝ)) * Polynomial.X ^ s

/-- `∏ (1 - c_j X)`. -/
noncomputable def Dp (q : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 q, (1 - Polynomial.C (c q j) * Polynomial.X)

lemma coeff_Rp (q r : ℕ) :
    (Rp q).coeff r = if r < q + 1 then (-1) ^ r * ((2 * q - r).choose r : ℝ) else 0 := by
  unfold Rp
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (q + 1)) r]
  simp only [Finset.mem_range]

lemma degree_Rp (q : ℕ) : (Rp q).degree < ((q + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_Rp, if_neg (by omega)]

lemma degree_Dp (q : ℕ) : (Dp q).degree < ((q + 1 : ℕ) : WithBot ℕ) := by
  have h1 : (Dp q).natDegree ≤ q := by
    unfold Dp
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h2 : ∀ j ∈ Finset.Icc 1 q,
        (1 - Polynomial.C (c q j) * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      intro j _
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_one]
      exact max_le (by norm_num)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    refine (Finset.sum_le_sum h2).trans ?_
    simp
  refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
  exact_mod_cast Nat.lt_succ_of_le h1

lemma eval_Rp_inv {q j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ q) : (Rp q).eval (c q j)⁻¹ = 0 := by
  have hc := c_pos h1 h2
  unfold Rp
  rw [Polynomial.eval_finsetSum]
  have hterm : ∀ s ∈ Finset.range (q + 1),
      (Polynomial.C ((-1) ^ s * ((2 * q - s).choose s : ℝ)) * Polynomial.X ^ s).eval (c q j)⁻¹ =
        ((c q j)⁻¹) ^ q * ((-1) ^ s * ((2 * q - s).choose s : ℝ) * (c q j) ^ (q - s)) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have e : ((c q j)⁻¹) ^ s = ((c q j)⁻¹) ^ q * (c q j) ^ (q - s) := by
      obtain ⟨d, rfl⟩ : ∃ d, q = s + d := ⟨q - s, by omega⟩
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow,
        mul_one]
    rw [e]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, root h1 h2, mul_zero]

lemma Dp_eq_Rp (q : ℕ) : Dp q = Rp q := by
  classical
  set S : Finset ℝ := insert 0 ((Finset.Icc 1 q).image (fun j => (c q j)⁻¹)) with hS
  have hinj : Set.InjOn (fun j => (c q j)⁻¹) (Finset.Icc 1 q : Set ℕ) := by
    intro i hi j hj h
    exact c_injOn q hi hj (inv_injective h)
  have h0 : (0 : ℝ) ∉ (Finset.Icc 1 q).image (fun j => (c q j)⁻¹) := by
    intro h
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Icc] at hj
    have := c_pos hj.1 hj.2
    exact (inv_pos.mpr this).ne' hj0
  have hcard : S.card = q + 1 := by
    rw [hS, Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq S
  · rw [hcard]; exact degree_Dp q
  · rw [hcard]; exact degree_Rp q
  · intro x hx
    rw [hS, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · have e1 : (Dp q).eval 0 = 1 := by
        unfold Dp
        rw [Polynomial.eval_prod]
        simp
      have e2 : (Rp q).eval 0 = 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_Rp]
        simp
      rw [e1, e2]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_Icc.mp hj
      rw [eval_Rp_inv hj'.1 hj'.2]
      unfold Dp
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero hj
      have hc := c_pos hj'.1 hj'.2
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [mul_inv_cancel₀ hc.ne', sub_self]

/-! ### The numerator -/

/-- `∑_j ∏_{i ≠ j} (1 - c_i X)`. -/
noncomputable def Np (q : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 q, ∏ i ∈ (Finset.Icc 1 q).erase j,
    (1 - Polynomial.C (c q i) * Polynomial.X)

lemma Np_eq (q : ℕ) :
    Np q = Polynomial.C (q : ℝ) * Dp q - Polynomial.X * Polynomial.derivative (Dp q) := by
  classical
  have hd : Polynomial.derivative (Dp q) =
      ∑ j ∈ Finset.Icc 1 q, (∏ i ∈ (Finset.Icc 1 q).erase j,
        (1 - Polynomial.C (c q i) * Polynomial.X)) * (-Polynomial.C (c q j)) := by
    unfold Dp
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp
  have hj : ∀ j ∈ Finset.Icc 1 q,
      (∏ i ∈ (Finset.Icc 1 q).erase j, (1 - Polynomial.C (c q i) * Polynomial.X)) =
        Dp q - Polynomial.X * ((∏ i ∈ (Finset.Icc 1 q).erase j,
          (1 - Polynomial.C (c q i) * Polynomial.X)) * (-Polynomial.C (c q j))) := by
    intro j hj
    have := Finset.prod_erase_mul (Finset.Icc 1 q)
      (fun i => (1 - Polynomial.C (c q i) * Polynomial.X : Polynomial ℝ)) hj
    unfold Dp
    rw [← this]
    ring
  unfold Np
  rw [Finset.sum_congr rfl hj, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hd, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  simp

lemma coeff_Np (q r : ℕ) :
    (Np q).coeff r =
      if r < q then ((q : ℝ) - r) * (-1) ^ r * ((2 * q - r).choose r : ℝ) else 0 := by
  rw [Np_eq, Dp_eq_Rp, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hX : (Polynomial.X * Polynomial.derivative (Rp q)).coeff r = (r : ℝ) * (Rp q).coeff r := by
    rcases r with _ | r
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  rw [hX, coeff_Rp]
  by_cases h1 : r < q
  · rw [if_pos (by omega), if_pos h1]
    ring
  · by_cases h2 : r = q
    · subst h2
      rw [if_pos (by omega), if_neg h1]
      ring
    · rw [if_neg (by omega), if_neg h1]
      ring

/-! ### The column generating function -/

lemma geom (a : ℝ) : PowerSeries.mk (fun n => a ^ n) * (1 - PowerSeries.C a * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk]
  rcases n with _ | n
  · have : (PowerSeries.mk (fun n => a ^ n) * (PowerSeries.C a * X) : PowerSeries ℝ) =
        (PowerSeries.C a * PowerSeries.mk (fun n => a ^ n)) * X := by ring
    rw [this, coeff_zero_mul_X]
    simp
  · have : (PowerSeries.mk (fun n => a ^ n) * (PowerSeries.C a * X) : PowerSeries ℝ) =
        (PowerSeries.C a * PowerSeries.mk (fun n => a ^ n)) * X := by ring
    rw [this, coeff_succ_mul_X, coeff_C_mul, coeff_mk, coeff_one]
    rw [if_neg (by omega)]
    ring

lemma T_eq (n q : ℕ) : T n q = ∑ j ∈ Finset.Icc 1 q, (c q j) ^ n := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold c th
  rw [← pow_mul, mul_pow]

lemma coe_Dp (q : ℕ) :
    ((Dp q : Polynomial ℝ) : PowerSeries ℝ) =
      ∏ j ∈ Finset.Icc 1 q, (1 - PowerSeries.C (c q j) * X) := by
  unfold Dp
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Polynomial.coeToPowerSeries.ringHom_apply]
  simp

lemma coe_Rp (q : ℕ) : ((Rp q : Polynomial ℝ) : PowerSeries ℝ) = den q := by
  ext r
  rw [Polynomial.coeff_coe, coeff_Rp]
  unfold den
  rw [map_sum]
  simp only [PowerSeries.algebraMap_eq, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (q + 1)) r]
  simp only [Finset.mem_range]

lemma coe_Np (q : ℕ) : ((Np q : Polynomial ℝ) : PowerSeries ℝ) = num q := by
  ext r
  rw [Polynomial.coeff_coe, coeff_Np]
  unfold num
  rw [map_sum]
  simp only [PowerSeries.algebraMap_eq, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range q) r]
  simp only [Finset.mem_range]

theorem column (q : ℕ) : PowerSeries.mk (fun n => T n q) * den q = num q := by
  classical
  have hmk : PowerSeries.mk (fun n => T n q) =
      ∑ j ∈ Finset.Icc 1 q, PowerSeries.mk (fun n => (c q j) ^ n) := by
    ext n
    rw [coeff_mk, map_sum, T_eq]
    simp only [coeff_mk]
  rw [← coe_Rp, ← Dp_eq_Rp, coe_Dp, hmk, Finset.sum_mul, ← coe_Np]
  unfold Np
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [map_prod, ← Finset.mul_prod_erase (Finset.Icc 1 q)
    (fun i => (1 - PowerSeries.C (c q i) * X : PowerSeries ℝ)) hj, ← mul_assoc, geom, one_mul]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Polynomial.coeToPowerSeries.ringHom_apply]
  simp



/-! ### The rows -/

/-- `(2 cos φ)^(2n) = ∑_k C(2n, k) cos ((2k - 2n) φ)`. -/
lemma cos_pow (φ : ℝ) (n : ℕ) :
    (2 * Real.cos φ) ^ (2 * n) =
      ∑ k ∈ Finset.range (2 * n + 1),
        ((2 * n).choose k : ℝ) * Real.cos ((2 * (k : ℝ) - 2 * n) * φ) := by
  have h : ((2 * Real.cos φ : ℝ) : ℂ) =
      Complex.exp (φ * Complex.I) + Complex.exp (-φ * Complex.I) := by
    rw [← Complex.two_cos]
    push_cast
    ring
  have h2 : (((2 * Real.cos φ) ^ (2 * n) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (2 * n + 1), (((2 * n).choose k : ℝ) : ℂ) *
        Complex.exp (((2 * (k : ℝ) - 2 * n) * φ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_pow, h, add_pow]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ 2 * n := by
      have := Finset.mem_range.mp hk
      omega
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast [Nat.cast_sub hk']
    ring
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.re_sum] at h3
  rw [h3]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `2 sin (x/2) ∑_{j=1}^m cos (j x) = sin ((m + 1/2) x) - sin (x/2)`. -/
lemma sum_cos (x : ℝ) (m : ℕ) :
    2 * Real.sin (x / 2) * ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * x) =
      Real.sin (((m : ℝ) + 1 / 2) * x) - Real.sin (x / 2) := by
  induction m with
  | zero =>
    have e : (((0 : ℕ) : ℝ) + 1 / 2) * x = x / 2 := by push_cast; ring
    rw [e, sub_self, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, mul_zero]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have hs := Real.sin_sub_sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * x) (((m : ℝ) + 1 / 2) * x)
    have e1 : ((((m + 1 : ℕ) : ℝ) + 1 / 2) * x - ((m : ℝ) + 1 / 2) * x) / 2 = x / 2 := by
      push_cast
      ring
    have e2 : ((((m + 1 : ℕ) : ℝ) + 1 / 2) * x + ((m : ℝ) + 1 / 2) * x) / 2 =
        ((m + 1 : ℕ) : ℝ) * x := by
      push_cast
      ring
    rw [e1, e2] at hs
    linarith

/-- For `0 < |a| < N`, `∑_{j=1}^q cos (j · 2aπ/N) = -1/2` when `N = 2q + 1`. -/
lemma sum_cos_eq (q : ℕ) (a : ℤ) (ha : a ≠ 0) (hlt : |a| ≤ q) :
    ∑ j ∈ Finset.Icc 1 q, Real.cos ((j : ℝ) * (2 * (a : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) =
      -(1 / 2) := by
  have hq : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
  have h := sum_cos (2 * (a : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) q
  have e1 : ((q : ℝ) + 1 / 2) * (2 * (a : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) = (a : ℝ) * Real.pi := by
    field_simp
  have e2 : 2 * (a : ℝ) * Real.pi / (2 * (q : ℝ) + 1) / 2 =
      (a : ℝ) * Real.pi / (2 * (q : ℝ) + 1) := by ring
  rw [e1, e2, Real.sin_int_mul_pi] at h
  have habs : |(a : ℝ)| ≤ q := by exact_mod_cast hlt
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hsin : Real.sin ((a : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) ≠ 0 := by
    have hpi := Real.pi_pos
    have hb := abs_le.mp habs
    rcases lt_or_gt_of_ne ha' with hneg | hpos
    · apply ne_of_lt
      apply Real.sin_neg_of_neg_of_neg_pi_lt
      · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hpi) hq
      · rw [lt_div_iff₀ hq]
        nlinarith
    · apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ hq]
        nlinarith
  have h2 : 2 * Real.sin ((a : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) *
      (∑ j ∈ Finset.Icc 1 q, Real.cos ((j : ℝ) * (2 * (a : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) +
        1 / 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by linarith : Real.sin ((a : ℝ) * Real.pi / (2 * (q : ℝ) + 1)) = 0) hsin
  · linarith

/-- For `q ≥ n` the entry `T n q` is a linear function of `q`. -/
lemma lin (n : ℕ) : ∃ A B : ℝ, ∀ q : ℕ, n ≤ q → T n q = A * q + B := by
  classical
  refine ⟨((2 * n).choose n : ℝ),
    -(1 / 2) * ∑ k ∈ (Finset.range (2 * n + 1)).erase n, ((2 * n).choose k : ℝ), ?_⟩
  intro q hq
  have hT : T n q = ∑ j ∈ Finset.Icc 1 q,
      (2 * Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n) := by
    unfold T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow]
  rw [hT, Finset.sum_congr rfl (fun j _ => cos_pow _ n), Finset.sum_comm]
  have hn : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hn]
  have hmid : ∑ j ∈ Finset.Icc 1 q, ((2 * n).choose n : ℝ) *
      Real.cos ((2 * (n : ℝ) - 2 * n) * ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) =
        ((2 * n).choose n : ℝ) * q := by
    have : ∀ j ∈ Finset.Icc 1 q, ((2 * n).choose n : ℝ) *
        Real.cos ((2 * (n : ℝ) - 2 * n) * ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) =
          ((2 * n).choose n : ℝ) := by
      intro j _
      rw [sub_self, zero_mul, Real.cos_zero, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  have hoff : ∀ k ∈ (Finset.range (2 * n + 1)).erase n,
      ∑ j ∈ Finset.Icc 1 q, ((2 * n).choose k : ℝ) *
        Real.cos ((2 * (k : ℝ) - 2 * n) * ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) =
          -(1 / 2) * ((2 * n).choose k : ℝ) := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_range] at hk
    have ha : ((k : ℤ) - n) ≠ 0 := by omega
    have hab : |((k : ℤ) - n)| ≤ q := by
      rw [abs_le]
      constructor <;> omega
    have h := sum_cos_eq q ((k : ℤ) - n) ha hab
    rw [← Finset.mul_sum]
    have e : ∀ j ∈ Finset.Icc 1 q,
        Real.cos ((2 * (k : ℝ) - 2 * n) * ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) =
          Real.cos ((j : ℝ) * (2 * (((k : ℤ) - n : ℤ) : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) := by
      intro j _
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl e, h]
    ring
  rw [hmid, Finset.sum_congr rfl hoff, ← Finset.mul_sum]

theorem rows (n : ℕ) : ∃ H : Polynomial ℝ,
    PowerSeries.mk (fun k => T n (k + 1)) * (1 - X) ^ 2 = (H : PowerSeries ℝ) := by
  obtain ⟨A, B, hAB⟩ := lin n
  refine ⟨trunc (n + 2) (PowerSeries.mk (fun k => T n (k + 1)) * (1 - X) ^ 2), ?_⟩
  ext m
  rw [Polynomial.coeff_coe, coeff_trunc]
  by_cases hm : m < n + 2
  · rw [if_pos hm]
  · rw [if_neg hm]
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
    have hexp : (PowerSeries.mk (fun k => T n (k + 1)) * (1 - X) ^ 2 : PowerSeries ℝ) =
        PowerSeries.mk (fun k => T n (k + 1)) -
          PowerSeries.C 2 * (PowerSeries.mk (fun k => T n (k + 1)) * X) +
          PowerSeries.mk (fun k => T n (k + 1)) * X ^ 2 := by
      have h2 : (PowerSeries.C 2 : PowerSeries ℝ) = 2 := by
        rw [map_ofNat]
      rw [h2]
      ring
    rw [hexp, map_add, map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_mul_X_pow, coeff_mk, coeff_mk,
      coeff_mk]
    rw [hAB (i + 2 + 1) (by omega), hAB (i + 1 + 1) (by omega), hAB (i + 1) (by omega)]
    push_cast
    ring

end A186740Corrected

open OMA.S_oeis_a186740 A186740Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a186740.main := by
  exact ⟨fun q _ => column q, fun n => rows n⟩
