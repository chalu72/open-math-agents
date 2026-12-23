import OMAStatements.S_mo_178711

import Mathlib

/-!
# MathOverflow 178711, Step 1 with K ≥ 2: false for N = 6, K = 5

A maximiser exists by compactness. If two neighbouring coordinates of an admissible point coincide, four of the six
terms of the objective vanish and the other two are squared Vandermonde products V(t)² of five points of [0,1]. With
the Fekete points F = {0, (1 ± √(3/7))/2, 1/2, 1} and their Lagrange basis l_i one has V(t) = det(l_i(t_j))·V(F), and
Σ l_i(s)² = 1 − (245/4)·s(1−s)·((2s−1)((2s−1)² − 3/7))² ≤ 1 on [0,1], so Hadamard's inequality gives
V(t)² ≤ V(F)² = 27/210827008. Hence such a point has objective at most 27/105413504, while the point
(0, 1/6, 4/9, 5/9, 5/6, 1) gives 68772265625/266834907194665104, which is larger. So every maximiser is strictly
increasing and takes 6 > 5 distinct values.
-/

namespace Mo178711Corrected
open OMA.S_mo_178711

/-- Hadamard's determinant inequality for real 5 x 5 matrices with rows of norm at most 1. -/
theorem had5 (A : Matrix (Fin 5) (Fin 5) ℝ) (hA : ∀ i, ∑ j, A i j ^ 2 ≤ 1) : A.det ^ 2 ≤ 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  let v : Fin 5 → EuclideanSpace ℝ (Fin 5) := fun i => WithLp.toLp 2 (A i)
  have h1 := (b.toBasis.orientation).abs_volumeForm_apply_le v
  rw [(b.toBasis.orientation).volumeForm_robust b rfl, Module.Basis.det_apply] at h1
  have h2 : b.toBasis.toMatrix v = A.transpose := by
    ext i j
    simp [b, v, Module.Basis.toMatrix_apply, Matrix.transpose_apply]
  rw [h2, Matrix.det_transpose] at h1
  have h3 : ∏ i, ‖v i‖ ≤ 1 := by
    apply Finset.prod_le_one
    · intro i _
      exact norm_nonneg _
    · intro i _
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_one.mpr
      simpa [v, sq_abs] using hA i
  have h4 : |A.det| ≤ 1 := h1.trans h3
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h4

/-- Lagrange basis polynomials at the Fekete points, in the variable u = 2 s - 1. -/
noncomputable def lag (r u : ℝ) : Fin 5 → ℝ :=
  ![7 / 8 * u * (u ^ 2 - 3 / 7) * (u - 1),
    -(49 / 24) * u * (u ^ 2 - 1) * (u - r),
    7 / 3 * (u ^ 2 - 1) * (u ^ 2 - 3 / 7),
    -(49 / 24) * u * (u ^ 2 - 1) * (u + r),
    7 / 8 * u * (u ^ 2 - 3 / 7) * (u + 1)]

noncomputable def fek (r : ℝ) : Fin 5 → ℝ := ![0, (1 - r) / 2, 1 / 2, (1 + r) / 2, 1]

theorem lag_sq (r s : ℝ) (h : r ^ 2 = 3 / 7) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∑ i, lag r (2 * s - 1) i ^ 2 ≤ 1 := by
  have key : ∑ i, lag r (2 * s - 1) i ^ 2 =
      1 - 245 / 4 * (s * (1 - s)) * ((2 * s - 1) * ((2 * s - 1) ^ 2 - 3 / 7)) ^ 2 := by
    rw [Fin.sum_univ_five]
    simp only [lag, Matrix.cons_val]
    linear_combination (2 * (49 / 24) ^ 2 * (2 * s - 1) ^ 2 * ((2 * s - 1) ^ 2 - 1) ^ 2) * h
  rw [key]
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
    (sq_nonneg ((2 * s - 1) * ((2 * s - 1) ^ 2 - 3 / 7)))
  linarith

theorem lag_pow (r s : ℝ) (h : r ^ 2 = 3 / 7) (k : Fin 5) :
    ∑ i, lag r (2 * s - 1) i * fek r i ^ (k : ℕ) = s ^ (k : ℕ) := by
  have a2 : ((1 - r) / 2) ^ 2 = 5 / 14 - 1 / 2 * r := by linear_combination 1 / 4 * h
  have b2 : ((1 + r) / 2) ^ 2 = 5 / 14 + 1 / 2 * r := by linear_combination 1 / 4 * h
  have a3 : ((1 - r) / 2) ^ 3 = 2 / 7 - 3 / 7 * r := by
    rw [pow_succ, a2]; linear_combination 1 / 4 * h
  have b3 : ((1 + r) / 2) ^ 3 = 2 / 7 + 3 / 7 * r := by
    rw [pow_succ, b2]; linear_combination 1 / 4 * h
  have a4 : ((1 - r) / 2) ^ 4 = 23 / 98 - 5 / 14 * r := by
    rw [pow_succ, a3]; linear_combination 3 / 14 * h
  have b4 : ((1 + r) / 2) ^ 4 = 23 / 98 + 5 / 14 * r := by
    rw [pow_succ, b3]; linear_combination 3 / 14 * h
  rw [Fin.sum_univ_five]
  fin_cases k
  · simp only [lag, fek, Matrix.cons_val]
    norm_num
    ring
  · simp only [lag, fek, Matrix.cons_val, pow_one]
    linear_combination (-(49 / 24) * (2 * s - 1) * ((2 * s - 1) ^ 2 - 1)) * h
  · simp only [lag, fek, Matrix.cons_val, a2, b2]
    linear_combination (-(49 / 24) * (2 * s - 1) * ((2 * s - 1) ^ 2 - 1)) * h
  · simp only [lag, fek, Matrix.cons_val, a3, b3]
    linear_combination (-(49 / 24) * (6 / 7) * (2 * s - 1) * ((2 * s - 1) ^ 2 - 1)) * h
  · simp only [lag, fek, Matrix.cons_val, a4, b4]
    linear_combination (-(49 / 24) * (5 / 7) * (2 * s - 1) * ((2 * s - 1) ^ 2 - 1)) * h

noncomputable def vdm (a b c d e : ℝ) : ℝ :=
  (b - a) * (c - a) * (d - a) * (e - a) * ((c - b) * (d - b) * (e - b)) *
    ((d - c) * (e - c)) * (e - d)

theorem det_vdm (t : Fin 5 → ℝ) :
    (Matrix.vandermonde t).det = vdm (t 0) (t 1) (t 2) (t 3) (t 4) := by
  have e0 : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have e1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
  have e2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
  have e3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have e4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  rw [Matrix.det_vandermonde, Fin.prod_univ_five, e0, e1, e2, e3, e4]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, vdm]
  ring

theorem vdm_fek (r : ℝ) (h : r ^ 2 = 3 / 7) :
    (Matrix.vandermonde (fek r)).det ^ 2 = 27 / 210827008 := by
  have h1 : (Matrix.vandermonde (fek r)).det = ((1 - r ^ 2) / 4) ^ 2 * (r ^ 2 * r) / 16 := by
    rw [det_vdm]
    simp only [vdm, fek, Matrix.cons_val]
    ring
  rw [h1, h]
  linear_combination (((1 - 3 / 7) / 4) ^ 2 * (3 / 7) / 16 : ℝ) ^ 2 * h

/-- The sharp Fekete bound for five points of [0, 1]. -/
theorem fekete5 (t : Fin 5 → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    vdm (t 0) (t 1) (t 2) (t 3) (t 4) ^ 2 ≤ 27 / 210827008 := by
  obtain ⟨r, h⟩ : ∃ r : ℝ, r ^ 2 = 3 / 7 := ⟨Real.sqrt (3 / 7), Real.sq_sqrt (by norm_num)⟩
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun j i => lag r (2 * t j - 1) i
  have hm : A * Matrix.vandermonde (fek r) = Matrix.vandermonde t := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, A, Matrix.of_apply]
    exact lag_pow r (t j) h k
  have hA : A.det ^ 2 ≤ 1 := had5 A fun i => lag_sq r (t i) h (ht i).1 (ht i).2
  rw [← det_vdm, ← hm, Matrix.det_mul, mul_pow, vdm_fek r h]
  linarith

theorem value65 (x : Fin 6 → ℝ) : value 6 5 x =
    vdm (x 1) (x 2) (x 3) (x 4) (x 5) ^ 2 + vdm (x 0) (x 2) (x 3) (x 4) (x 5) ^ 2 +
    vdm (x 0) (x 1) (x 3) (x 4) (x 5) ^ 2 + vdm (x 0) (x 1) (x 2) (x 4) (x 5) ^ 2 +
    vdm (x 0) (x 1) (x 2) (x 3) (x 5) ^ 2 + vdm (x 0) (x 1) (x 2) (x 3) (x 4) ^ 2 := by
  have hp : (Finset.univ : Finset (Fin 6)).powersetCard 5 =
      Finset.univ.image (fun m : Fin 6 => Finset.univ.map m.succAboveEmb) := by
    decide +kernel
  have hi : Function.Injective (fun m : Fin 6 =>
      (Finset.univ : Finset (Fin 5)).map m.succAboveEmb) := by
    decide +kernel
  have hs : ∀ m : Fin 6, (∏ i ∈ (Finset.univ : Finset (Fin 5)).map m.succAboveEmb,
      ∏ j ∈ ((Finset.univ : Finset (Fin 5)).map m.succAboveEmb).filter (fun j => i < j),
        (x j - x i) ^ 2) = vdm (x (m.succAbove 0)) (x (m.succAbove 1)) (x (m.succAbove 2))
          (x (m.succAbove 3)) (x (m.succAbove 4)) ^ 2 := by
    intro m
    rw [← det_vdm (fun i => x (m.succAbove i)), Matrix.det_vandermonde, Finset.prod_map,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_filter, Finset.prod_map, ← Finset.prod_pow, ← Finset.filter_lt_eq_Ioi,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.succAboveEmb_apply, Fin.succAbove_lt_succAbove_iff]
  unfold value
  rw [hp, Finset.sum_image (fun a _ b _ hab => hi hab), Fin.sum_univ_six]
  simp only [hs]
  rfl

theorem value_le (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (h : ∃ i : Fin 5, x i.castSucc = x i.succ) : value 6 5 x ≤ 27 / 105413504 := by
  have F : ∀ m : Fin 6, vdm (x (m.succAbove 0)) (x (m.succAbove 1)) (x (m.succAbove 2))
      (x (m.succAbove 3)) (x (m.succAbove 4)) ^ 2 ≤ 27 / 210827008 :=
    fun m => fekete5 (fun i => x (m.succAbove i)) fun i => hx _
  have f0 : vdm (x 1) (x 2) (x 3) (x 4) (x 5) ^ 2 ≤ 27 / 210827008 := F 0
  have f1 : vdm (x 0) (x 2) (x 3) (x 4) (x 5) ^ 2 ≤ 27 / 210827008 := F 1
  have f2 : vdm (x 0) (x 1) (x 3) (x 4) (x 5) ^ 2 ≤ 27 / 210827008 := F 2
  have f3 : vdm (x 0) (x 1) (x 2) (x 4) (x 5) ^ 2 ≤ 27 / 210827008 := F 3
  have f4 : vdm (x 0) (x 1) (x 2) (x 3) (x 5) ^ 2 ≤ 27 / 210827008 := F 4
  have f5 : vdm (x 0) (x 1) (x 2) (x 3) (x 4) ^ 2 ≤ 27 / 210827008 := F 5
  have z1 : ∀ a c d e : ℝ, vdm a a c d e = 0 := fun a c d e => by unfold vdm; ring
  have z2 : ∀ a b d e : ℝ, vdm a b b d e = 0 := fun a b d e => by unfold vdm; ring
  have z3 : ∀ a b c e : ℝ, vdm a b c c e = 0 := fun a b c e => by unfold vdm; ring
  have z4 : ∀ a b c d : ℝ, vdm a b c d d = 0 := fun a b c d => by unfold vdm; ring
  rw [value65]
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · have hi' : x 0 = x 1 := hi
    rw [hi'] at *
    simp only [z1, z2, z3, z4] at *
    linarith
  · have hi' : x 1 = x 2 := hi
    rw [hi'] at *
    simp only [z1, z2, z3, z4] at *
    linarith
  · have hi' : x 2 = x 3 := hi
    rw [hi'] at *
    simp only [z1, z2, z3, z4] at *
    linarith
  · have hi' : x 3 = x 4 := hi
    rw [hi'] at *
    simp only [z1, z2, z3, z4] at *
    linarith
  · have hi' : x 4 = x 5 := hi
    rw [hi'] at *
    simp only [z1, z2, z3, z4] at *
    linarith

noncomputable def wit : Fin 6 → ℝ := ![0, 1 / 6, 4 / 9, 5 / 9, 5 / 6, 1]

theorem wit_adm : admissible 6 wit := by
  constructor
  · rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i <;> simp [wit] <;> norm_num
  · intro i
    fin_cases i <;> simp [wit] <;> norm_num

theorem wit_val : 27 / 105413504 < value 6 5 wit := by
  rw [value65]
  simp only [wit, vdm, Matrix.cons_val]
  norm_num

theorem adm_compact (N : ℕ) : IsCompact {x : Fin N → ℝ | admissible N x} := by
  have h1 : IsCompact (Set.Icc (0 : Fin N → ℝ) 1) := isCompact_Icc
  have h2 : IsClosed {x : Fin N → ℝ | Monotone x} := isClosed_monotone
  have h3 : {x : Fin N → ℝ | admissible N x} = Set.Icc 0 1 ∩ {x | Monotone x} := by
    ext x
    simp only [admissible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply]
    exact ⟨fun h => ⟨⟨fun i => (h.2 i).1, fun i => (h.2 i).2⟩, h.1⟩,
      fun h => ⟨h.2, fun i => ⟨h.1.1 i, h.1.2 i⟩⟩⟩
  rw [h3]
  exact h1.inter_right h2

theorem value_cont (N K : ℕ) : Continuous (value N K) := by
  unfold value
  fun_prop

end Mo178711Corrected

open OMA.S_mo_178711 Mo178711Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro H
  obtain ⟨x, hx, hmax⟩ := (adm_compact 6).exists_isMaxOn ⟨wit, wit_adm⟩
    (value_cont 6 5).continuousOn
  have hx' : admissible 6 x := hx
  have hm : ∀ y : Fin 6 → ℝ, admissible 6 y → value 6 5 y ≤ value 6 5 x := fun y hy => hmax hy
  have hc := H 6 5 (by norm_num) (by norm_num) x hx' hm
  have hs : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (hx'.1 (Fin.castSucc_lt_succ).le) fun he => ?_
    have h1 := value_le x hx'.2 ⟨i, he⟩
    have h2 := hm wit wit_adm
    have h3 := wit_val
    linarith
  rw [Finset.card_image_of_injective _ hs.injective] at hc
  simp at hc
