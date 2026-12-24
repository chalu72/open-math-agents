import OMAStatements.S_mo_163388

import Mathlib

/-!
# MathOverflow 163388 with a non-degenerate potential: the uniform moment bound still fails

The potential takes the value 3/4 with probability 3/4 and −9/4 with probability 1/4 (mean 0, variance 27/16),
E = −7/4 and K = [−2, 2]. For n = 2^l cut the cycle into blocks of 2l + 4 sites; a block is successful when its
two central sites carry −9/4 and the 2l sites around them carry 3/4, which has probability (3/4)^(2l)/16. On a
successful block the vector with entries (−2)^(j−1) rising to the two centres and falling after them satisfies
‖(H − E)u‖² = 5/2 and ‖u‖² ≥ 4^l, so ‖(H − E)u‖ < (2/n)‖u‖. Vectors and residuals of different blocks have
disjoint supports, and a symmetric matrix then has at least as many eigenvalues within 2/n of E as there are
successful blocks. Hence the expectation of count^p is at least ⌊n/(2l + 4)⌋·(3/4)^(2l)/16, which is unbounded
along l = 2k (since 4·(3/4)² = 9/4 > 1), contradicting the bounded family of constants. The probability space is
an infinite product of two-point spaces, lifted to the universe of the statement.
-/

namespace Mo163388Changed
open OMA.S_mo_163388

-- ===== MODULE M1 the probability space: i.i.d. two-valued coordinates on ℕ → ULift Bool
-- uses: nothing. interface: p256_mu_prob, p256_indep, p256_ident, p256_mean, p256_memLp, p256_var,
-- p256_A_meas, p256_A_prob, p256_integrable_fin

noncomputable def p256_val.{u} (x : ULift.{u} Bool) : ℝ := if x.down then -9 / 4 else 3 / 4

theorem p256_ms.{u} (s : Set (ULift.{u} Bool)) : MeasurableSet s :=
  measurableSet_preimage_up.mp MeasurableSet.of_discrete

theorem p256_msc.{u} : MeasurableSingletonClass (ULift.{u} Bool) := ⟨fun _ => p256_ms _⟩

theorem p256_meas_val.{u} : Measurable p256_val.{u} := by
  have hmsc := p256_msc.{u}
  exact measurable_of_countable _

noncomputable def p256_nu.{u} : MeasureTheory.Measure (ULift.{u} Bool) :=
  ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac (ULift.up false) +
    ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac (ULift.up true)

theorem p256_nu_apply.{u} (c : Bool) :
    p256_nu.{u} {x | x.down = c} = ENNReal.ofReal (if c then 1 / 4 else 3 / 4) := by
  unfold p256_nu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.dirac_apply' _ (p256_ms _), MeasureTheory.Measure.dirac_apply' _ (p256_ms _)]
  cases c <;> simp

instance p256_nu_prob.{u} : MeasureTheory.IsProbabilityMeasure p256_nu.{u} := by
  refine ⟨?_⟩
  unfold p256_nu
  rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.smul_apply, MeasureTheory.measure_univ, MeasureTheory.measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem p256_int_nu.{u} (f : ULift.{u} Bool → ℝ) :
    ∫ x, f x ∂p256_nu.{u} = 3 / 4 * f (ULift.up false) + 1 / 4 * f (ULift.up true) := by
  have hmsc := p256_msc.{u}
  have h1 : MeasureTheory.Integrable f (ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac (ULift.up.{u} false)) :=
    MeasureTheory.Integrable.smul_measure MeasureTheory.Integrable.of_finite ENNReal.ofReal_ne_top
  have h2 : MeasureTheory.Integrable f (ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac (ULift.up.{u} true)) :=
    MeasureTheory.Integrable.smul_measure MeasureTheory.Integrable.of_finite ENNReal.ofReal_ne_top
  unfold p256_nu
  rw [MeasureTheory.integral_add_measure h1 h2, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    MeasureTheory.integral_dirac, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]

noncomputable def p256_mu.{u} : MeasureTheory.Measure (ℕ → ULift.{u} Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ => p256_nu.{u})

instance p256_mu_prob.{u} : MeasureTheory.IsProbabilityMeasure p256_mu.{u} := by
  unfold p256_mu; infer_instance

noncomputable def p256_V.{u} (n : ℕ+) (i : ZMod (n : ℕ)) (ω : ℕ → ULift.{u} Bool) : ℝ :=
  p256_val (ω (ZMod.val i))

theorem p256_meas_V.{u} (n : ℕ+) (i : ZMod (n : ℕ)) : Measurable (p256_V.{u} n i) :=
  p256_meas_val.comp (measurable_pi_apply _)

theorem p256_indep.{u} (n : ℕ+) : ProbabilityTheory.iIndepFun (p256_V.{u} n) p256_mu := by
  have h := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => p256_nu.{u}) (X := fun _ : ℕ => p256_val.{u})
    (fun _ => p256_meas_val)
  exact h.precomp (g := (ZMod.val : ZMod (n : ℕ) → ℕ)) (ZMod.val_injective _)

theorem p256_int_V.{u} (k : ℕ) (f : ULift.{u} Bool → ℝ) :
    ∫ ω, f (ω k) ∂p256_mu.{u} = 3 / 4 * f (ULift.up false) + 1 / 4 * f (ULift.up true) := by
  have hmsc := p256_msc.{u}
  have h := MeasureTheory.integral_map (μ := p256_mu.{u}) (φ := fun ω : ℕ → ULift.{u} Bool => ω k)
    (measurable_pi_apply k).aemeasurable (f := f) (measurable_of_countable f).aestronglyMeasurable
  rw [← h]
  unfold p256_mu
  rw [MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ => p256_nu.{u}) k]
  exact p256_int_nu f

theorem p256_mean.{u} (n : ℕ+) (i : ZMod (n : ℕ)) : ∫ ω, p256_V.{u} n i ω ∂p256_mu = 0 := by
  show ∫ ω, p256_val (ω (ZMod.val i)) ∂p256_mu = 0
  rw [p256_int_V (ZMod.val i) p256_val]
  norm_num [p256_val]

theorem p256_abs_val.{u} (x : ULift.{u} Bool) : |p256_val x| ≤ 9 / 4 := by
  unfold p256_val
  split_ifs <;> rw [abs_le] <;> constructor <;> norm_num

theorem p256_memLp.{u} (n : ℕ+) (i : ZMod (n : ℕ)) : MeasureTheory.MemLp (p256_V.{u} n i) 2 p256_mu :=
  MeasureTheory.MemLp.of_bound (p256_meas_V n i).aestronglyMeasurable (9 / 4)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact p256_abs_val _)

theorem p256_var.{u} (n : ℕ+) (i : ZMod (n : ℕ)) : 0 < ProbabilityTheory.variance (p256_V.{u} n i) p256_mu := by
  rw [ProbabilityTheory.variance_of_integral_eq_zero (p256_meas_V n i).aemeasurable (p256_mean n i)]
  show 0 < ∫ ω, (p256_val (ω (ZMod.val i))) ^ 2 ∂p256_mu
  rw [p256_int_V (ZMod.val i) (fun x => (p256_val x) ^ 2)]
  norm_num [p256_val]

theorem p256_law.{u} (k : ℕ) :
    MeasureTheory.Measure.map (fun ω : ℕ → ULift.{u} Bool => p256_val.{u} (ω k)) p256_mu.{u} =
      MeasureTheory.Measure.map p256_val.{u} p256_nu.{u} := by
  have h := MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ => p256_nu.{u}) k
  have h2 := MeasureTheory.Measure.map_map (μ := p256_mu.{u}) p256_meas_val.{u} (measurable_pi_apply k)
  unfold p256_mu at h2 ⊢
  rw [h] at h2
  exact h2.symm

theorem p256_ident.{u} (n m : ℕ+) (i : ZMod (n : ℕ)) (j : ZMod (m : ℕ)) :
    ProbabilityTheory.IdentDistrib (p256_V.{u} n i) (p256_V.{u} m j) p256_mu.{u} p256_mu.{u} :=
  ⟨(p256_meas_V n i).aemeasurable, (p256_meas_V m j).aemeasurable,
    (p256_law.{u} _).trans (p256_law.{u} _).symm⟩

def p256_A.{u} (l a : ℕ) : Set (ℕ → ULift.{u} Bool) :=
  Set.pi (Finset.Ico (a + 1) (a + 2 * l + 3) : Set ℕ)
    (fun k => {x : ULift.{u} Bool | x.down = decide (k = a + l + 1 ∨ k = a + l + 2)})

theorem p256_A_meas.{u} (l a : ℕ) : MeasurableSet (p256_A.{u} l a) :=
  MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => p256_ms _)

theorem p256_A_prob.{u} (l a : ℕ) : p256_mu.{u}.real (p256_A l a) = (3 / 4) ^ (2 * l) / 16 := by
  have hk : ∀ k : ℕ, (p256_nu.{u} {x | x.down = decide (k = a + l + 1 ∨ k = a + l + 2)}).toReal =
      if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4 := by
    intro k
    rw [p256_nu_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
    by_cases hc : k = a + l + 1 ∨ k = a + l + 2
    · rw [if_pos hc, if_pos (decide_eq_true hc)]
    · rw [if_neg hc, if_neg (by simpa using hc)]
  have e1 : ∏ k ∈ Finset.Ico (a + 1) (a + l + 1),
      (if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4) = (3 / 4) ^ l := by
    have h := Finset.prod_eq_pow_card (s := Finset.Ico (a + 1) (a + l + 1))
      (f := fun k => if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4) (b := 3 / 4)
      (fun k hk => if_neg (by rw [Finset.mem_Ico] at hk; omega))
    rw [h, Nat.card_Ico]
    congr 1
    omega
  have e2 : ∏ k ∈ Finset.Ico (a + l + 1) (a + l + 3),
      (if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4) = (1 / 4) ^ 2 := by
    have h := Finset.prod_eq_pow_card (s := Finset.Ico (a + l + 1) (a + l + 3))
      (f := fun k => if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4) (b := 1 / 4)
      (fun k hk => if_pos (by rw [Finset.mem_Ico] at hk; omega))
    rw [h, Nat.card_Ico]
    congr 1
    omega
  have e3 : ∏ k ∈ Finset.Ico (a + l + 3) (a + 2 * l + 3),
      (if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4) = (3 / 4) ^ l := by
    have h := Finset.prod_eq_pow_card (s := Finset.Ico (a + l + 3) (a + 2 * l + 3))
      (f := fun k => if (k = a + l + 1 ∨ k = a + l + 2) then (1 / 4 : ℝ) else 3 / 4) (b := 3 / 4)
      (fun k hk => if_neg (by rw [Finset.mem_Ico] at hk; omega))
    rw [h, Nat.card_Ico]
    congr 1
    omega
  unfold p256_A p256_mu
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.infinitePi_pi (μ := fun _ : ℕ => p256_nu.{u})
    (s := Finset.Ico (a + 1) (a + 2 * l + 3))
    (t := fun k => {x : ULift.{u} Bool | x.down = decide (k = a + l + 1 ∨ k = a + l + 2)})
    (fun _ _ => p256_ms _), ENNReal.toReal_prod]
  simp only [hk]
  rw [← Finset.prod_Ico_consecutive _ (by omega : a + 1 ≤ a + l + 1)
    (by omega : a + l + 1 ≤ a + 2 * l + 3),
    ← Finset.prod_Ico_consecutive _ (by omega : a + l + 1 ≤ a + l + 3)
    (by omega : a + l + 3 ≤ a + 2 * l + 3), e1, e2, e3]
  ring

theorem p256_integrable_fin.{u} (n : ℕ+) (F : (ZMod (n : ℕ) → Bool) → ℝ) :
    MeasureTheory.Integrable (fun ω : ℕ → ULift.{u} Bool => F (fun i => (ω (ZMod.val i)).down)) p256_mu := by
  have hpi : Measurable (fun (ω : ℕ → ULift.{u} Bool) (i : ZMod (n : ℕ)) => (ω (ZMod.val i)).down) :=
    measurable_pi_lambda _ (fun i => measurable_down.comp (measurable_pi_apply _))
  have hfin := MeasureTheory.Measure.isFiniteMeasure_map p256_mu.{u}
    (fun (ω : ℕ → ULift.{u} Bool) (i : ZMod (n : ℕ)) => (ω (ZMod.val i)).down)
  exact (MeasureTheory.integrable_map_measure (μ := p256_mu.{u})
    (f := fun (ω : ℕ → ULift.{u} Bool) (i : ZMod (n : ℕ)) => (ω (ZMod.val i)).down) (g := F)
    (measurable_of_countable F).aestronglyMeasurable hpi.aemeasurable).mp MeasureTheory.Integrable.of_finite

-- ===== MODULE M2 spectral counting for a real symmetric matrix
-- uses: nothing. interface: p256_count_ge

theorem p256_parseval {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x y : ι → ℝ) :
    dotProduct x y = ∑ j, dotProduct (hA.eigenvectorBasis j).ofLp x *
      dotProduct (hA.eigenvectorBasis j).ofLp y := by
  have h := OrthonormalBasis.sum_inner_mul_inner hA.eigenvectorBasis (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm x y, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm y]

theorem p256_coef {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ι → ℝ) (j : ι) :
    dotProduct (hA.eigenvectorBasis j).ofLp (A.mulVec x) =
      hA.eigenvalues j * dotProduct (hA.eigenvectorBasis j).ofLp x := by
  have hT : A.transpose = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hA.mulVec_eigenvectorBasis j,
    smul_dotProduct, smul_eq_mul]

theorem p256_spec_lower {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (E δ : ℝ) (hδ : 0 ≤ δ) (x : ι → ℝ)
    (hx : ∀ j, |hA.eigenvalues j - E| ≤ δ → dotProduct (hA.eigenvectorBasis j).ofLp x = 0) :
    δ ^ 2 * dotProduct x x ≤ dotProduct (A.mulVec x - E • x) (A.mulVec x - E • x) := by
  rw [p256_parseval hA x x, p256_parseval hA (A.mulVec x - E • x) (A.mulVec x - E • x), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : dotProduct (hA.eigenvectorBasis j).ofLp (A.mulVec x - E • x) =
      (hA.eigenvalues j - E) * dotProduct (hA.eigenvectorBasis j).ofLp x := by
    rw [dotProduct_sub, p256_coef hA x j, dotProduct_smul, smul_eq_mul]; ring
  rw [hc]
  by_cases hj : |hA.eigenvalues j - E| ≤ δ
  · rw [hx j hj]; simp
  · have h1 : δ ^ 2 ≤ (hA.eigenvalues j - E) ^ 2 := by
      have h2 := le_of_lt (not_le.mp hj)
      calc δ ^ 2 ≤ |hA.eigenvalues j - E| ^ 2 := pow_le_pow_left₀ hδ h2 2
        _ = (hA.eigenvalues j - E) ^ 2 := sq_abs _
    nlinarith [mul_nonneg (sub_nonneg.mpr h1)
      (mul_self_nonneg (dotProduct (hA.eigenvectorBasis j).ofLp x))]

theorem p256_orth_sum {ι κ : Type} [Fintype ι] [Fintype κ] (w : κ → ι → ℝ)
    (hw : ∀ b b', b ≠ b' → dotProduct (w b) (w b') = 0) (c : κ → ℝ) :
    dotProduct (∑ b, c b • w b) (∑ b, c b • w b) = ∑ b, c b ^ 2 * dotProduct (w b) (w b) := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single b]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  · intro b' _ hb'
    rw [smul_dotProduct, dotProduct_smul, hw b b' (Ne.symm hb')]; simp
  · intro h; exact absurd (Finset.mem_univ b) h

theorem p256_count_ge {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (E δ : ℝ) (hδ : 0 ≤ δ) (u : κ → ι → ℝ)
    (hu : ∀ b b', b ≠ b' → dotProduct (u b) (u b') = 0)
    (hr : ∀ b b', b ≠ b' →
      dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b') - E • u b') = 0)
    (hlt : ∀ b, dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b) - E • u b)
      < δ ^ 2 * dotProduct (u b) (u b))
    (inst : DecidablePred fun x : ℝ => |x - E| ≤ δ) :
    Fintype.card κ ≤ (@Multiset.filter ℝ (fun x => |x - E| ≤ δ) inst A.charpoly.roots).card := by
  classical
  have hcard : (@Multiset.filter ℝ (fun x => |x - E| ≤ δ) inst A.charpoly.roots).card =
      Fintype.card {j : ι // |hA.eigenvalues j - E| ≤ δ} := by
    rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
      Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    simp only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq]
  rw [hcard]
  let M : Matrix {j : ι // |hA.eigenvalues j - E| ≤ δ} κ ℝ :=
    fun j b => dotProduct (hA.eigenvectorBasis j.1).ofLp (u b)
  have hM : ∀ (c : κ → ℝ) (j : {j : ι // |hA.eigenvalues j - E| ≤ δ}),
      M.mulVec c j = dotProduct (hA.eigenvectorBasis j.1).ofLp (∑ b, c b • u b) := by
    intro c j
    rw [dotProduct_sum]
    simp only [Matrix.mulVec, dotProduct, M, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin M)).2 fun c hc => ?_
    have hx : ∀ j, |hA.eigenvalues j - E| ≤ δ →
        dotProduct (hA.eigenvectorBasis j).ofLp (∑ b, c b • u b) = 0 := by
      intro j hj
      rw [← hM c ⟨j, hj⟩]
      have h0 := congrFun hc ⟨j, hj⟩
      simpa using h0
    have hlow := p256_spec_lower hA E δ hδ (∑ b, c b • u b) hx
    have hres : A.mulVec (∑ b, c b • u b) - E • ∑ b, c b • u b =
        ∑ b, c b • (A.mulVec (u b) - E • u b) := by
      rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mulVec_smul, smul_sub, smul_comm]
    rw [hres, p256_orth_sum u hu c, p256_orth_sum (fun b => A.mulVec (u b) - E • u b) hr c,
      Finset.mul_sum] at hlow
    have hterm : ∀ b ∈ Finset.univ, 0 ≤ c b ^ 2 * (δ ^ 2 * dotProduct (u b) (u b) -
        dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b) - E • u b)) := by
      intro b _
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hlt b).le)
    have hsum : ∑ b, c b ^ 2 * (δ ^ 2 * dotProduct (u b) (u b) -
        dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b) - E • u b)) ≤ 0 := by
      have e : ∑ b, c b ^ 2 * (δ ^ 2 * dotProduct (u b) (u b) -
          dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b) - E • u b)) =
          ∑ b, δ ^ 2 * (c b ^ 2 * dotProduct (u b) (u b)) -
          ∑ b, c b ^ 2 * dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b) - E • u b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [e]; linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (le_antisymm hsum (Finset.sum_nonneg hterm))
    funext b
    have hb := hzero b (Finset.mem_univ b)
    have hpos : 0 < δ ^ 2 * dotProduct (u b) (u b) -
        dotProduct (A.mulVec (u b) - E • u b) (A.mulVec (u b) - E • u b) := sub_pos.mpr (hlt b)
    rcases mul_eq_zero.1 hb with h | h
    · simpa using h
    · exact absurd h (ne_of_gt hpos)
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
  exact hfin

-- ===== MODULE M3 trial vectors on the cycle
-- uses: M2 (p256_count_ge). interface: p256_det

theorem p256_mulVec {N : ℕ} [NeZero N] (v x : ZMod N → ℝ) (i : ZMod N) :
    (hamiltonian v).mulVec x i = x (i + 1) + x (i - 1) + v i * x i := by
  have h1 : ∀ j : ZMod N, (j + 1 = i) = (j = i - 1) := fun j => propext eq_sub_iff_add_eq.symm
  simp only [hamiltonian, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply,
    Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, h1,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem p256_herm {N : ℕ} [NeZero N] (v : ZMod N → ℝ) : (hamiltonian v).IsHermitian := by
  unfold hamiltonian
  refine Matrix.IsHermitian.add ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, star_trivial]
    exact add_comm _ _
  · exact Matrix.isHermitian_diagonal v

theorem p256_val_succ {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : ZMod N) :
    (i + 1).val = if i.val + 1 = N then 0 else i.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  have h := ZMod.val_lt i
  split_ifs with h2
  · rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem p256_shift {N : ℕ} [NeZero N] (hN : 2 ≤ N) (U : ℤ → ℝ) (h0 : ∀ k : ℤ, k ≤ 0 → U k = 0)
    (h1 : ∀ k : ℤ, (N : ℤ) - 1 ≤ k → U k = 0) (i : ZMod N) :
    U ((i + 1).val : ℤ) = U ((i.val : ℤ) + 1) ∧ U ((i - 1).val : ℤ) = U ((i.val : ℤ) - 1) := by
  have key : ∀ j : ZMod N, U ((j + 1).val : ℤ) = U ((j.val : ℤ) + 1) := by
    intro j
    rw [p256_val_succ hN j]
    split_ifs with h
    · rw [h0 _ (by simp), h1 _ (by omega)]
    · push_cast; rfl
  refine ⟨key i, ?_⟩
  have h2 := p256_val_succ hN (i - 1)
  rw [sub_add_cancel] at h2
  have h3 := ZMod.val_lt (i - 1)
  split_ifs at h2 with h
  · rw [h2, h1 _ (by omega), h0 _ (by simp)]
  · have e : ((i.val : ℤ) - 1) = ((i - 1).val : ℤ) := by rw [h2]; push_cast; ring
    rw [e]

noncomputable def p256_g (l : ℕ) (j : ℤ) : ℝ :=
  if 1 ≤ j ∧ j ≤ (l : ℤ) + 1 then (-2 : ℝ) ^ (j - 1).toNat
  else if (l : ℤ) + 2 ≤ j ∧ j ≤ 2 * (l : ℤ) + 2 then (-2 : ℝ) ^ (2 * (l : ℤ) + 2 - j).toNat else 0

noncomputable def p256_r (l : ℕ) (j : ℤ) : ℝ :=
  (if j = 0 ∨ j = 2 * (l : ℤ) + 3 then (1 : ℝ) else 0) +
    (if j = 1 ∨ j = 2 * (l : ℤ) + 2 then (1 / 2 : ℝ) else 0)

noncomputable def p256_u (N l a : ℕ) (i : ZMod N) : ℝ := p256_g l ((ZMod.val i : ℤ) - a)

theorem p256_g_left (l : ℕ) (j : ℤ) (m : ℕ) (hj : j = (m : ℤ) + 1) (hm : m ≤ l) :
    p256_g l j = (-2 : ℝ) ^ m := by
  unfold p256_g
  rw [if_pos (by omega)]
  congr 1
  omega

theorem p256_g_right (l : ℕ) (j : ℤ) (m : ℕ) (hj : j = 2 * (l : ℤ) + 2 - (m : ℤ)) (hm : m ≤ l) :
    p256_g l j = (-2 : ℝ) ^ m := by
  unfold p256_g
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem p256_g_zero (l : ℕ) (j : ℤ) (h : j ≤ 0 ∨ 2 * (l : ℤ) + 3 ≤ j) : p256_g l j = 0 := by
  unfold p256_g
  rw [if_neg (by omega), if_neg (by omega)]

theorem p256_g_supp (l : ℕ) (j : ℤ) (h : p256_g l j ≠ 0) : 1 ≤ j ∧ j ≤ 2 * (l : ℤ) + 2 := by
  by_contra hc
  exact h (p256_g_zero l j (by omega))

theorem p256_r_supp (l : ℕ) (j : ℤ) (h : p256_r l j ≠ 0) : 0 ≤ j ∧ j ≤ 2 * (l : ℤ) + 3 := by
  by_contra hc
  apply h
  unfold p256_r
  rw [if_neg (by omega), if_neg (by omega)]
  norm_num

theorem p256_rho (l : ℕ) (hl : 1 ≤ l) (j : ℤ) :
    p256_g l (j + 1) + p256_g l (j - 1) +
      (if j = (l : ℤ) + 1 ∨ j = (l : ℤ) + 2 then (-1 / 2 : ℝ) else 5 / 2) * p256_g l j = p256_r l j := by
  unfold p256_r
  rcases lt_or_ge j 0 with hneg | hnn
  · rw [p256_g_zero l (j + 1) (by omega), p256_g_zero l (j - 1) (by omega), p256_g_zero l j (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
  obtain ⟨s0, hs0⟩ : ∃ s0, l = s0 + 1 := ⟨l - 1, by omega⟩
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · rw [p256_g_left l ((t : ℤ) + 1) 0 (by omega) (by omega), p256_g_zero l ((t : ℤ) - 1) (by omega),
      p256_g_zero l (t : ℤ) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t 2 with h1 | h1
  · rw [p256_g_left l ((t : ℤ) + 1) 1 (by omega) (by omega), p256_g_zero l ((t : ℤ) - 1) (by omega),
      p256_g_left l (t : ℤ) 0 (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t (l + 1) with h2 | h2
  · obtain ⟨s, hs⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [p256_g_left l ((t : ℤ) + 1) (s + 2) (by omega) (by omega),
      p256_g_left l ((t : ℤ) - 1) s (by omega) (by omega),
      p256_g_left l (t : ℤ) (s + 1) (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t (l + 2) with h3 | h3
  · rw [p256_g_right l ((t : ℤ) + 1) (s0 + 1) (by omega) (by omega),
      p256_g_left l ((t : ℤ) - 1) s0 (by omega) (by omega),
      p256_g_left l (t : ℤ) (s0 + 1) (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t (l + 3) with h4 | h4
  · rw [p256_g_right l ((t : ℤ) + 1) s0 (by omega) (by omega),
      p256_g_left l ((t : ℤ) - 1) (s0 + 1) (by omega) (by omega),
      p256_g_right l (t : ℤ) (s0 + 1) (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t (2 * l + 2) with h5 | h5
  · obtain ⟨s, hs⟩ : ∃ s, t + (s + 1) = 2 * l + 2 := ⟨2 * l + 1 - t, by omega⟩
    rw [p256_g_right l ((t : ℤ) + 1) s (by omega) (by omega),
      p256_g_right l ((t : ℤ) - 1) (s + 2) (by omega) (by omega),
      p256_g_right l (t : ℤ) (s + 1) (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t (2 * l + 3) with h6 | h6
  · rw [p256_g_zero l ((t : ℤ) + 1) (by omega), p256_g_right l ((t : ℤ) - 1) 1 (by omega) (by omega),
      p256_g_right l (t : ℤ) 0 (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  rcases Nat.lt_or_ge t (2 * l + 4) with h7 | h7
  · rw [p256_g_zero l ((t : ℤ) + 1) (by omega), p256_g_right l ((t : ℤ) - 1) 0 (by omega) (by omega),
      p256_g_zero l (t : ℤ) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [p256_g_zero l ((t : ℤ) + 1) (by omega), p256_g_zero l ((t : ℤ) - 1) (by omega),
      p256_g_zero l (t : ℤ) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring

theorem p256_resid {N : ℕ} [NeZero N] (l a : ℕ) (hl : 1 ≤ l) (ha : a + (2 * l + 4) ≤ N) (v : ZMod N → ℝ)
    (hv : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * l + 2 →
      v ((a + j : ℕ) : ZMod N) = if j = l + 1 ∨ j = l + 2 then (-9 / 4 : ℝ) else 3 / 4)
    (i : ZMod N) :
    (hamiltonian v).mulVec (p256_u N l a) i - (-7 / 4 : ℝ) * p256_u N l a i =
      p256_r l ((ZMod.val i : ℤ) - (a : ℤ)) := by
  obtain ⟨e1, e2⟩ := p256_shift (by omega : 2 ≤ N) (fun k : ℤ => p256_g l (k - (a : ℤ)))
    (fun k hk => p256_g_zero l _ (by omega)) (fun k hk => p256_g_zero l _ (by omega)) i
  have hw : (v i + 7 / 4) * p256_g l ((i.val : ℤ) - (a : ℤ)) =
      (if (i.val : ℤ) - (a : ℤ) = (l : ℤ) + 1 ∨ (i.val : ℤ) - (a : ℤ) = (l : ℤ) + 2 then (-1 / 2 : ℝ)
        else 5 / 2) * p256_g l ((i.val : ℤ) - (a : ℤ)) := by
    by_cases hg : p256_g l ((i.val : ℤ) - (a : ℤ)) = 0
    · rw [hg]; simp
    · obtain ⟨h1, h2⟩ := p256_g_supp l _ hg
      obtain ⟨j, hj⟩ : ∃ j : ℕ, i.val = a + j := ⟨i.val - a, by omega⟩
      have hi : i = ((a + j : ℕ) : ZMod N) := by rw [← hj, ZMod.natCast_zmod_val]
      have hvi := hv j (by omega) (by omega)
      rw [← hi] at hvi
      rw [hvi]
      congr 1
      split_ifs <;> first | (exfalso; omega) | norm_num
  rw [p256_mulVec, ← p256_rho l hl ((ZMod.val i : ℤ) - (a : ℤ))]
  have e3 : ((i.val : ℤ) - (a : ℤ) + 1) = ((i.val : ℤ) + 1 - (a : ℤ)) := by ring
  have e4 : ((i.val : ℤ) - (a : ℤ) - 1) = ((i.val : ℤ) - 1 - (a : ℤ)) := by ring
  rw [e3, e4]
  simp only [p256_u]
  rw [e1, e2]
  linear_combination hw

theorem p256_uu {N : ℕ} [NeZero N] (l a : ℕ) (ha : a + (2 * l + 4) ≤ N) :
    (4 : ℝ) ^ l ≤ dotProduct (p256_u N l a) (p256_u N l a) := by
  have h1 : ((a + l + 1 : ℕ) : ZMod N).val = a + l + 1 := ZMod.val_cast_of_lt (by omega)
  have h2 : p256_u N l a ((a + l + 1 : ℕ) : ZMod N) = (-2 : ℝ) ^ l := by
    unfold p256_u
    rw [h1]
    exact p256_g_left l _ l (by push_cast; ring) le_rfl
  have h3 : p256_u N l a ((a + l + 1 : ℕ) : ZMod N) * p256_u N l a ((a + l + 1 : ℕ) : ZMod N) ≤
      dotProduct (p256_u N l a) (p256_u N l a) :=
    Finset.single_le_sum (f := fun i => p256_u N l a i * p256_u N l a i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ _)
  rw [h2, ← mul_pow] at h3
  norm_num at h3
  exact h3

theorem p256_sum_val {N : ℕ} [NeZero N] (m : ℕ) (hm : m < N) :
    ∑ i : ZMod N, (if i.val = m then (1 : ℝ) else 0) = 1 := by
  have h : ∀ i : ZMod N, (i.val = m) = (i = ((m : ℕ) : ZMod N)) := by
    intro i
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, ZMod.natCast_zmod_val]
    · rw [h, ZMod.val_cast_of_lt hm]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem p256_rr {N : ℕ} [NeZero N] (l a : ℕ) (ha : a + (2 * l + 4) ≤ N) :
    ∑ i : ZMod N, p256_r l ((i.val : ℤ) - (a : ℤ)) * p256_r l ((i.val : ℤ) - (a : ℤ)) = 5 / 2 := by
  have h : ∀ i : ZMod N, p256_r l ((i.val : ℤ) - (a : ℤ)) * p256_r l ((i.val : ℤ) - (a : ℤ)) =
      (if i.val = a then (1 : ℝ) else 0) + (if i.val = a + (2 * l + 3) then (1 : ℝ) else 0)
      + 1 / 4 * (if i.val = a + 1 then (1 : ℝ) else 0)
      + 1 / 4 * (if i.val = a + (2 * l + 2) then (1 : ℝ) else 0) := by
    intro i
    unfold p256_r
    split_ifs <;> first | (exfalso; omega) | norm_num
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [p256_sum_val a (by omega), p256_sum_val _ (by omega), p256_sum_val _ (by omega),
    p256_sum_val _ (by omega)]
  norm_num

theorem p256_u_orth {N : ℕ} [NeZero N] (l a a' : ℕ)
    (h : a + (2 * l + 4) ≤ a' ∨ a' + (2 * l + 4) ≤ a) (i : ZMod N) :
    p256_u N l a i * p256_u N l a' i = 0 := by
  by_contra hc
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hc
  have h3 := p256_g_supp l _ h1
  have h4 := p256_g_supp l _ h2
  omega

theorem p256_r_orth (l a a' : ℕ) (h : a + (2 * l + 4) ≤ a' ∨ a' + (2 * l + 4) ≤ a) (k : ℤ) :
    p256_r l (k - (a : ℤ)) * p256_r l (k - (a' : ℤ)) = 0 := by
  by_contra hc
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hc
  have h3 := p256_r_supp l _ h1
  have h4 := p256_r_supp l _ h2
  omega

theorem p256_start_sep (B b b' : ℕ) (h : b ≠ b') : b * B + B ≤ b' * B ∨ b' * B + B ≤ b * B := by
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · left
    calc b * B + B = (b + 1) * B := (Nat.succ_mul b B).symm
      _ ≤ b' * B := Nat.mul_le_mul_right B h1
  · right
    calc b' * B + B = (b' + 1) * B := (Nat.succ_mul b' B).symm
      _ ≤ b * B := Nat.mul_le_mul_right B h1

theorem p256_det {N : ℕ} [NeZero N] (l : ℕ) (hl : 1 ≤ l) (hN : N ≤ 2 ^ l) (v : ZMod N → ℝ) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b * (2 * l + 4) + (2 * l + 4) ≤ N ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 2 * l + 2 →
      v ((b * (2 * l + 4) + j : ℕ) : ZMod N) = if j = l + 1 ∨ j = l + 2 then (-9 / 4 : ℝ) else 3 / 4)
    (inst : DecidablePred fun x : ℝ => |x - (-7 / 4)| ≤ 2 / (N : ℝ)) :
    T.card ≤ (@Multiset.filter ℝ (fun x => |x - (-7 / 4)| ≤ 2 / (N : ℝ)) inst
      (hamiltonian v).charpoly.roots).card := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hres : ∀ (b : ↥T) (i : ZMod N),
      ((hamiltonian v).mulVec (p256_u N l (b.1 * (2 * l + 4))) -
        (-7 / 4 : ℝ) • p256_u N l (b.1 * (2 * l + 4))) i
        = p256_r l ((i.val : ℤ) - ((b.1 * (2 * l + 4) : ℕ) : ℤ)) := by
    intro b i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact p256_resid l _ hl (hT b.1 b.2).1 v (hT b.1 b.2).2 i
  rw [← Fintype.card_coe T]
  refine p256_count_ge (hamiltonian v) (p256_herm v) (-7 / 4) (2 / (N : ℝ)) (by positivity)
    (fun b : ↥T => p256_u N l (b.1 * (2 * l + 4))) ?_ ?_ ?_ inst
  · intro b b' hbb
    have hne : b.1 ≠ b'.1 := fun h => hbb (Subtype.ext h)
    simp only [dotProduct]
    exact Finset.sum_eq_zero fun i _ => p256_u_orth l _ _ (p256_start_sep _ _ _ hne) i
  · intro b b' hbb
    have hne : b.1 ≠ b'.1 := fun h => hbb (Subtype.ext h)
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hres b i, hres b' i]
    exact p256_r_orth l _ _ (p256_start_sep _ _ _ hne) _
  · intro b
    have h1 : dotProduct ((hamiltonian v).mulVec (p256_u N l (b.1 * (2 * l + 4))) -
        (-7 / 4 : ℝ) • p256_u N l (b.1 * (2 * l + 4)))
        ((hamiltonian v).mulVec (p256_u N l (b.1 * (2 * l + 4))) -
        (-7 / 4 : ℝ) • p256_u N l (b.1 * (2 * l + 4))) = 5 / 2 := by
      simp only [dotProduct, hres b]
      exact p256_rr l _ (hT b.1 b.2).1
    have h2 := p256_uu (N := N) l (b.1 * (2 * l + 4)) (hT b.1 b.2).1
    have h3 : (N : ℝ) ^ 2 ≤ 4 ^ l := by
      have h5 : (N : ℝ) ≤ 2 ^ l := by exact_mod_cast hN
      calc (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ l) ^ 2 := pow_le_pow_left₀ hNpos.le h5 2
        _ = 4 ^ l := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : (4 : ℝ) ≤ (2 / (N : ℝ)) ^ 2 * 4 ^ l := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [h1]
    linarith

-- ===== MODULE M4 from successful blocks to the moment bound
-- uses: M1 (p256_A_meas, p256_A_prob, p256_integrable_fin), M3 (p256_det). interface: p256_lower, p256_growth

theorem p256_nat_rpow (m : ℕ) (p : ℝ) (hp : 1 < p) : (m : ℝ) ≤ Real.rpow (m : ℝ) p := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [Real.rpow_eq_pow, Nat.cast_zero, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_eq_pow]
    exact Real.self_le_rpow_of_one_le (by exact_mod_cast h) hp.le

theorem p256_window (n : ℕ+) (v : ZMod (n : ℕ) → ℝ)
    (inst : DecidablePred fun x : ℝ => |x - (-7 / 4)| ≤ 2 / ((n : ℕ) : ℝ)) :
    (@Multiset.filter ℝ (fun x => |x - (-7 / 4)| ≤ 2 / ((n : ℕ) : ℝ)) inst
      (hamiltonian v).charpoly.roots).card ≤ microscopicCount n v (-7 / 4) (Set.Icc (-2) 2) := by
  unfold microscopicCount
  dsimp only
  refine Multiset.card_le_card (@Multiset.monotone_filter_right ℝ _ _ _ inst
    (fun _ => Classical.propDecidable _) ?_)
  intro x hx
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  rw [abs_le] at hx
  have e : ((n : ℕ) : ℝ) * (2 / ((n : ℕ) : ℝ)) = 2 := by field_simp
  rw [Set.mem_Icc]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 hn.le]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 hn.le]

theorem p256_count_succ.{u} (p : ℝ) (hp : 1 < p) (l : ℕ) (hl : 1 ≤ l) (n : ℕ+) (hn : (n : ℕ) = 2 ^ l)
    (nb : ℕ) (hnb : nb * (2 * l + 4) ≤ (n : ℕ)) (ω : ℕ → ULift.{u} Bool) :
    ∑ b ∈ Finset.range nb,
        (p256_A.{u} l (b * (2 * l + 4))).indicator (1 : (ℕ → ULift.{u} Bool) → ℝ) ω ≤
      Real.rpow (microscopicCount n (fun i => p256_V.{u} n i ω) (-7 / 4) (Set.Icc (-2) 2) : ℝ) p := by
  classical
  have hcard : ∑ b ∈ Finset.range nb,
      (p256_A.{u} l (b * (2 * l + 4))).indicator (1 : (ℕ → ULift.{u} Bool) → ℝ) ω =
      (((Finset.range nb).filter (fun b => ω ∈ p256_A.{u} l (b * (2 * l + 4)))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : ω ∈ p256_A.{u} l (b * (2 * l + 4))
    · simp [h]
    · simp [h]
  rw [hcard]
  refine le_trans ?_ (p256_nat_rpow _ p hp)
  rw [Nat.cast_le]
  refine le_trans (p256_det l hl (le_of_eq hn) (fun i => p256_V.{u} n i ω) _ ?_
    (fun _ => Classical.propDecidable _)) (p256_window n _ _)
  intro b hb
  rw [Finset.mem_filter, Finset.mem_range] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hfit : b * (2 * l + 4) + (2 * l + 4) ≤ (n : ℕ) := by
    calc b * (2 * l + 4) + (2 * l + 4) = (b + 1) * (2 * l + 4) := (Nat.succ_mul _ _).symm
      _ ≤ nb * (2 * l + 4) := Nat.mul_le_mul_right _ hb1
      _ ≤ (n : ℕ) := hnb
  refine ⟨hfit, fun j hj1 hj2 => ?_⟩
  unfold p256_A at hb2
  generalize b * (2 * l + 4) = a at hb2 hfit ⊢
  have hval : ((a + j : ℕ) : ZMod (n : ℕ)).val = a + j := ZMod.val_cast_of_lt (by omega)
  have hmem : (ω (a + j)).down = decide (a + j = a + l + 1 ∨ a + j = a + l + 2) :=
    hb2 (a + j) (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hd : decide (a + j = a + l + 1 ∨ a + j = a + l + 2) = decide (j = l + 1 ∨ j = l + 2) :=
    decide_eq_decide.mpr (by omega)
  show p256_val (ω (((a + j : ℕ) : ZMod (n : ℕ)).val)) = _
  rw [hval]
  unfold p256_val
  rw [hmem, hd]
  simp only [decide_eq_true_eq]

theorem p256_lower.{u} (p : ℝ) (hp : 1 < p) (l : ℕ) (hl : 1 ≤ l) (n : ℕ+) (hn : (n : ℕ) = 2 ^ l)
    (nb : ℕ) (hnb : nb * (2 * l + 4) ≤ (n : ℕ)) :
    (nb : ℝ) * ((3 / 4) ^ (2 * l) / 16) ≤
      ∫ ω, Real.rpow (microscopicCount n (fun i => p256_V.{u} n i ω) (-7 / 4) (Set.Icc (-2) 2) : ℝ) p
        ∂p256_mu.{u} := by
  have hint0 : ∀ b ∈ Finset.range nb, MeasureTheory.Integrable
      (fun ω => (p256_A.{u} l (b * (2 * l + 4))).indicator (1 : (ℕ → ULift.{u} Bool) → ℝ) ω) p256_mu.{u} :=
    fun b _ => (MeasureTheory.integrable_const (1 : ℝ)).indicator (p256_A_meas _ _)
  have hint1 : MeasureTheory.Integrable (fun ω : ℕ → ULift.{u} Bool => ∑ b ∈ Finset.range nb,
      (p256_A.{u} l (b * (2 * l + 4))).indicator (1 : (ℕ → ULift.{u} Bool) → ℝ) ω) p256_mu.{u} :=
    MeasureTheory.integrable_finsetSum _ hint0
  have hint2 : MeasureTheory.Integrable (fun ω : ℕ → ULift.{u} Bool =>
      Real.rpow (microscopicCount n (fun i => p256_V.{u} n i ω) (-7 / 4) (Set.Icc (-2) 2) : ℝ) p)
      p256_mu.{u} :=
    p256_integrable_fin.{u} n (fun β => Real.rpow (microscopicCount n
      (fun i => if β i then (-9 / 4 : ℝ) else 3 / 4) (-7 / 4) (Set.Icc (-2) 2) : ℝ) p)
  have hmono := MeasureTheory.integral_mono hint1 hint2 (fun ω => p256_count_succ.{u} p hp l hl n hn nb hnb ω)
  rw [MeasureTheory.integral_finsetSum _ hint0] at hmono
  simp only [MeasureTheory.integral_indicator_one (p256_A_meas _ _), p256_A_prob, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hmono
  exact hmono

theorem p256_growth (k : ℕ) :
    (((k : ℝ) + 1) / 256 - 1) / 16 ≤
      ((2 ^ (2 * k) / (2 * (2 * k) + 4) : ℕ) : ℝ) * ((3 / 4) ^ (2 * (2 * k)) / 16) := by
  have hdiv : 2 ^ (2 * k) < 2 ^ (2 * k) / (2 * (2 * k) + 4) * (2 * (2 * k) + 4) + (2 * (2 * k) + 4) :=
    Nat.lt_div_mul_add (by omega)
  generalize 2 ^ (2 * k) / (2 * (2 * k) + 4) = nb at hdiv ⊢
  have hdivR : (2 : ℝ) ^ (2 * k) < (nb : ℝ) * (4 * k + 4) + (4 * k + 4) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdiv
    push_cast at h
    linarith
  have hy0 : (0 : ℝ) < (3 / 4) ^ (2 * (2 * k)) := by positivity
  have hy1 : (3 / 4 : ℝ) ^ (2 * (2 * k)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx : (1 + (k : ℝ) / 8) ^ 2 ≤ (2 : ℝ) ^ (2 * k) * (3 / 4) ^ (2 * (2 * k)) := by
    have h1 : (2 : ℝ) ^ (2 * k) * (3 / 4) ^ (2 * (2 * k)) = ((9 / 8 : ℝ) ^ k) ^ 2 := by
      rw [pow_mul (3 / 4 : ℝ) 2 (2 * k), ← mul_pow, ← pow_mul (9 / 8 : ℝ) k 2, mul_comm k 2]
      norm_num
    have h2 : 1 + (k : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ k := by
      have h := one_add_mul_le_pow (a := (1 / 8 : ℝ)) (by norm_num) k
      calc 1 + (k : ℝ) / 8 = 1 + (k : ℝ) * (1 / 8) := by ring
        _ ≤ (1 + 1 / 8) ^ k := h
        _ = (9 / 8) ^ k := by norm_num
    rw [h1]
    exact pow_le_pow_left₀ (by positivity) h2 2
  generalize (3 / 4 : ℝ) ^ (2 * (2 * k)) = y at hy0 hy1 hx ⊢
  have h3 : (1 + (k : ℝ) / 8) ^ 2 < ((nb : ℝ) * (4 * k + 4) + (4 * k + 4)) * y :=
    lt_of_le_of_lt hx (mul_lt_mul_of_pos_right hdivR hy0)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : ((k : ℝ) + 1) / 256 - 1 ≤ (nb : ℝ) * y := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < 4 * k + 4),
      mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ 4 * k + 4)]
  linarith

end Mo163388Changed

open OMA.S_mo_163388 Mo163388Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163388.main) := by
  intro h
  obtain ⟨p, C, hp, hC, hB⟩ := @h (ℕ → ULift Bool) _ p256_mu _ p256_V p256_indep p256_ident
    p256_mean p256_memLp p256_var (Set.Icc (-2) 2) isCompact_Icc
  obtain ⟨Bd, hBd⟩ := hB
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (256 * (16 * Bd + 1)))
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
    exact_mod_cast h1.le
  have hk2 : 256 * (16 * Bd + 1) < k := lt_of_le_of_lt (le_max_right _ _) hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ+, (n : ℕ) = 2 ^ (2 * k) := ⟨⟨2 ^ (2 * k), by positivity⟩, rfl⟩
  have hlow := p256_lower p hp (2 * k) (by omega) n hn (2 ^ (2 * k) / (2 * (2 * k) + 4))
    (by rw [hn]; exact Nat.div_mul_le_self _ _)
  have hE : (-7 / 4 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hup := hC n (-7 / 4) hE
  have hbd : C n (-7 / 4) ≤ Bd := hBd ⟨n, -7 / 4, hE, rfl⟩
  have hg := p256_growth k
  linarith
