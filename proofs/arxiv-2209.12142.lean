import OMAStatements.S_arxiv_2209_12142

import Mathlib

/-!
# arXiv 2209.12142, converse of Theorem 2 with at least one agent: still false

n = 1: the regulator 0 and one agent 1, joined by an edge; input (1, 1), running and terminal weights 0, horizon 1.
The agent's input column is (1, 1) as well. The Riccati equations hold with K = 0, the cost of the agent is half the integral
of the square of its action, so the zero action is a Nash equilibrium for every regulator input and every initial state.
The difference d = x₀ − x₁ of the two states satisfies d' = d for all inputs and actions, so the state (1, 0) cannot be
reached from 0: the game is not controllable. The block column of `boundary` is an eigenvector of the augmented matrix
with eigenvalue 1, so boundary 0 = 0 and boundary 1 = e⁻¹: the two vertices have different boundary rows and there is no
obstruction.
-/

namespace Arxiv220912142Changed
open OMA.S_arxiv_2209_12142

noncomputable def p237_g : Game 1 where
  graph := ⊤
  regulatorAdjacent := fun i => (Fin.succ_ne_zero i).symm
  input := fun _ => 1
  running := fun _ => 0
  terminal := fun _ => 0
  runningSymm := fun _ => Matrix.isSymm_zero
  terminalSymm := fun _ => Matrix.isSymm_zero
  horizon := 1
  horizonPos := one_pos

theorem p237_horizon : p237_g.horizon = 1 := rfl

theorem p237_input (v : Vertex 1) : p237_g.input v = 1 := rfl

theorem p237_running (i : Fin 1) : p237_g.running i = 0 := rfl

theorem p237_agentInput (i : Fin 1) (v : Vertex 1) : p237_g.agentInput i v = 1 := by
  have h : i.succ = v ∨ p237_g.graph.Adj i.succ v := by
    by_cases hv : i.succ = v
    · exact Or.inl hv
    · exact Or.inr hv
  unfold Game.agentInput
  rw [if_pos h]

theorem p237_terminalExtended (i : Fin 1) : p237_g.terminalExtended i = 0 := by
  ext v w
  unfold Game.terminalExtended
  cases v using Fin.cases with
  | zero => rfl
  | succ j =>
    cases w using Fin.cases with
    | zero => rfl
    | succ k => rfl

-- powers of a matrix acting on an eigen-column
theorem p237_pow_mul {ι κ : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (c : ℝ) (h : A * B = c • B) (n : ℕ) : A ^ n * B = c ^ n • B := by
  induction n with
  | zero => simp only [pow_zero, Matrix.one_mul, one_smul]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, h, Matrix.mul_smul, ih, smul_smul, pow_succ, mul_comm]

-- the matrix exponential acting on an eigen-column
open scoped Matrix.Norms.Operator in
theorem p237_exp_mul_eigen {ι κ : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (c : ℝ) (h : A * B = c • B) :
    NormedSpace.exp A * B = Real.exp c • B := by
  have hA : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hc : HasSum (fun n : ℕ => c ^ n / (n.factorial : ℝ)) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  ext i j
  have h1 : ∀ k, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (A ^ n) i k * B k j)
      (NormedSpace.exp A i k * B k j) := by
    intro k
    have h0 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * (A ^ n) i k) (NormedSpace.exp A i k) :=
      Pi.hasSum.mp (Pi.hasSum.mp hA i) k
    exact h0.mul_right (B k j)
  have h2 : HasSum (fun n : ℕ => ∑ k, ((n.factorial : ℝ)⁻¹) * (A ^ n) i k * B k j)
      (∑ k, NormedSpace.exp A i k * B k j) := hasSum_sum (fun k _ => h1 k)
  have h3 : (fun n : ℕ => ∑ k, ((n.factorial : ℝ)⁻¹) * (A ^ n) i k * B k j) =
      fun n => c ^ n / (n.factorial : ℝ) * B i j := by
    funext n
    have h4 := congrFun (congrFun (p237_pow_mul A B c h n) i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h4
    rw [div_eq_mul_inv, mul_comm (c ^ n), mul_assoc, ← h4, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => mul_assoc _ _ _)
  rw [h3] at h2
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  exact h2.unique (hc.mul_right (B i j))

-- the block column of `boundary` for the witness
noncomputable def p237_B : Matrix (AugmentedIndex 1) (Fin 1) ℝ :=
  Matrix.of fun (k : AugmentedIndex 1) (p : Fin 1) =>
    (Fin.cases ((1 : Matrix (Vertex 1) (Vertex 1) ℝ) k.2 p.succ)
      (fun i => -p237_g.terminalExtended i k.2 p.succ) k.1 : ℝ)

theorem p237_boundary_def (v : Vertex 1) (j : Fin 1) : p237_g.boundary v j =
    (NormedSpace.exp ((-p237_g.horizon) • p237_g.augmented) * p237_B) (0, v) j := rfl

theorem p237_B_apply (k : AugmentedIndex 1) (j : Fin 1) :
    p237_B k j = if k = (0, 1) then 1 else 0 := by
  obtain ⟨k1, k2⟩ := k
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  unfold p237_B
  rw [Matrix.of_apply]
  cases k1 using Fin.cases with
  | zero =>
    rw [Fin.cases_zero, Matrix.one_apply]
    fin_cases k2
    · simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one, zero_ne_one,
        ↓reduceIte, Prod.mk.injEq, and_false]
    · simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, Fin.succ_zero_eq_one, ↓reduceIte]
  | succ i =>
    rw [Fin.cases_succ, p237_terminalExtended]
    simp only [Matrix.zero_apply, neg_zero, Fin.isValue, Prod.mk.injEq, Fin.succ_ne_zero,
      false_and, ↓reduceIte]

theorem p237_aug_col (k : AugmentedIndex 1) :
    p237_g.augmented k (0, 1) = if k = (0, 1) then 1 else 0 := by
  obtain ⟨k1, k2⟩ := k
  unfold Game.augmented
  cases k1 using Fin.cases with
  | zero =>
    rw [Fin.cases_zero, Fin.cases_zero, Matrix.one_apply]
    fin_cases k2
    · simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte,
        Prod.mk.injEq, and_false]
    · simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, ↓reduceIte]
  | succ i =>
    rw [Fin.cases_succ, Fin.cases_zero, p237_running]
    simp only [Matrix.zero_apply, Fin.isValue, Prod.mk.injEq, Fin.succ_ne_zero, false_and,
      ↓reduceIte]

theorem p237_AB : ((-p237_g.horizon) • p237_g.augmented) * p237_B = (-1 : ℝ) • p237_B := by
  ext k j
  rw [Matrix.mul_apply, Matrix.smul_apply, p237_horizon]
  have h : ∀ l : AugmentedIndex 1, ((-1 : ℝ) • p237_g.augmented) k l * p237_B l j =
      if l = (0, 1) then (-1 : ℝ) * p237_g.augmented k (0, 1) else 0 := by
    intro l
    rw [p237_B_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hl : l = (0, 1)
    · rw [if_pos hl, if_pos hl, hl, mul_one]
    · rw [if_neg hl, if_neg hl, mul_zero]
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_ite_eq' Finset.univ (0, 1),
    if_pos (Finset.mem_univ _), p237_aug_col, p237_B_apply, smul_eq_mul]

theorem p237_boundary_eq (v : Vertex 1) (j : Fin 1) :
    p237_g.boundary v j = Real.exp (-1) * (if v = 1 then 1 else 0) := by
  rw [p237_boundary_def, p237_exp_mul_eigen _ _ (-1) p237_AB, Matrix.smul_apply, smul_eq_mul,
    p237_B_apply]
  congr 1
  by_cases hv : v = 1
  · rw [if_pos hv, if_pos (by rw [hv])]
  · rw [if_neg hv, if_neg (fun h => hv (Prod.ext_iff.mp h).2)]

theorem p237_no_obstruction : ¬ p237_g.obstruction := by
  unfold Game.obstruction
  rintro ⟨p, -, v, w, hvw, -, hb⟩
  have h0 := congrFun hb 0
  rw [p237_boundary_eq, p237_boundary_eq] at h0
  have h1 : (if v = 1 then (1 : ℝ) else 0) = if w = 1 then 1 else 0 :=
    mul_left_cancel₀ (Real.exp_pos (-1)).ne' h0
  apply hvw
  have hv := v.isLt
  have hw := w.isLt
  by_cases hv1 : v = 1
  · by_cases hw1 : w = 1
    · rw [hv1, hw1]
    · rw [if_pos hv1, if_neg hw1] at h1
      exact absurd h1 one_ne_zero
  · by_cases hw1 : w = 1
    · rw [if_neg hv1, if_pos hw1] at h1
      exact absurd h1.symm one_ne_zero
    · have hv2 : v.val ≠ 1 := fun h => hv1 (Fin.ext h)
      have hw2 : w.val ≠ 1 := fun h => hw1 (Fin.ext h)
      apply Fin.ext
      omega

-- a function with d' = d on [0, 1] satisfies d 1 = e * d 0
theorem p237_growth (d : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt d (d t) (Set.Icc (0 : ℝ) 1) t) :
    d 1 = Real.exp 1 * d 0 := by
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => d s * Real.exp (-s)) 0 (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h := (hd t ht).mul he.hasDerivWithinAt
    have hz : d t * Real.exp (-t) + d t * (Real.exp (-t) * (-1)) = 0 := by ring
    rw [hz] at h
    exact h
  have hcont : ContinuousOn (fun s => d s * Real.exp (-s)) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun t ht => (hf t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [neg_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_comm, mul_assoc, ← Real.exp_add]
  simp only [neg_add_cancel, Real.exp_zero, mul_one]

theorem p237_not_controllable : ¬ p237_g.controllable := by
  intro hc
  obtain ⟨u, a, x, -, hx0, hx1, -, hdyn, -⟩ :=
    hc (fun _ => 0) (fun v => if v = 0 then 1 else 0)
  rw [p237_horizon] at hx1
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => x s 0 - x s 1) (x t 0 - x t 1) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have h := (hdyn t ht 0).sub (hdyn t ht 1)
    simp only [p237_agentInput, p237_input, p237_horizon] at h
    have hz : x t 0 + ∑ i : Fin 1, 1 * a t i + 1 * u t -
        (x t 1 + ∑ i : Fin 1, 1 * a t i + 1 * u t) = x t 0 - x t 1 := by ring
    rw [hz] at h
    exact h
  have hg := p237_growth (fun s => x s 0 - x s 1) hd
  simp only [hx0, hx1] at hg
  norm_num at hg

-- a trajectory of z' = z + u on [0, 1] with a prescribed initial value
theorem p237_traj (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1)) (c : ℝ) :
    ∃ z : ℝ → ℝ, z 0 = c ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (z t + u t) (Set.Icc (0 : ℝ) 1) t := by
  have hU : Continuous (fun s : ℝ => u (max 0 (min 1 s))) :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have hF : Continuous (fun s : ℝ => Real.exp (-s) * u (max 0 (min 1 s))) :=
    (Real.continuous_exp.comp continuous_neg).mul hU
  refine ⟨fun t => Real.exp t * (c + ∫ s in (0 : ℝ)..t, Real.exp (-s) * u (max 0 (min 1 s))),
    ?_, ?_⟩
  · simp only [Real.exp_zero, intervalIntegral.integral_same, add_zero, one_mul]
  · intro t ht
    have hI := (hF.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h : HasDerivAt
        (fun y : ℝ => Real.exp y * (c + ∫ s in (0 : ℝ)..y, Real.exp (-s) * u (max 0 (min 1 s))))
        (Real.exp t * (c + ∫ s in (0 : ℝ)..t, Real.exp (-s) * u (max 0 (min 1 s))) +
          Real.exp t * (0 + Real.exp (-t) * u (max 0 (min 1 t)))) t :=
      (Real.hasDerivAt_exp t).mul ((hasDerivAt_const t c).add hI)
    have hclamp : max 0 (min 1 t) = t := by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hz : Real.exp t * (c + ∫ s in (0 : ℝ)..t, Real.exp (-s) * u (max 0 (min 1 s))) +
        Real.exp t * (0 + Real.exp (-t) * u (max 0 (min 1 t))) =
        Real.exp t * (c + ∫ s in (0 : ℝ)..t, Real.exp (-s) * u (max 0 (min 1 s))) + u t := by
      rw [hclamp, zero_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hz] at h
    exact h.hasDerivWithinAt

theorem p237_cost (i : Fin 1) (a : ℝ → Fin 1 → ℝ) (x : ℝ → State 1) :
    p237_g.cost i a x = (∫ t in (0 : ℝ)..1, (a t i) ^ 2) / 2 := by
  unfold Game.cost
  rw [p237_terminalExtended, p237_running, p237_horizon]
  simp only [Matrix.zero_mulVec, dotProduct_zero, zero_add, add_zero]

theorem p237_assumptionOne : p237_g.assumptionOne := by
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨fun _ => 0, (p237_terminalExtended i).symm, ?_⟩
    intro t _
    refine ⟨Matrix.isSymm_zero, ?_⟩
    intro v w
    rw [p237_running]
    simp only [neg_zero, sub_zero, zero_mul, mul_zero, add_zero, Matrix.zero_apply]
    exact hasDerivWithinAt_const _ _ _
  · intro initial u hu
    rw [p237_horizon] at hu
    choose z hz0 hz using fun v => p237_traj u hu (initial v)
    refine ⟨fun _ _ => 0, fun t v => z v t, funext hz0, fun _ => continuousOn_const, ?_, ?_⟩
    · intro t ht v
      rw [p237_horizon] at ht ⊢
      have h := hz v t ht
      have he : z v t + ∑ i : Fin 1, p237_g.agentInput i v * (0 : ℝ) + p237_g.input v * u t =
          z v t + u t := by
        simp only [mul_zero, Finset.sum_const_zero, add_zero, p237_input, one_mul]
      rw [he]
      exact h
    · intro i b y _ _ _ _
      rw [p237_cost, p237_cost]
      have h1 : (∫ t in (0 : ℝ)..1, ((0 : ℝ)) ^ 2) = 0 := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          intervalIntegral.integral_zero]
      have h2 : 0 ≤ ∫ t in (0 : ℝ)..1, (b t i) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
      rw [h1]
      linarith

end Arxiv220912142Changed

open OMA.S_arxiv_2209_12142 Arxiv220912142Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_12142.main) := by
  intro h
  exact p237_no_obstruction (h 1 p237_g Nat.one_pos p237_assumptionOne p237_not_controllable)
