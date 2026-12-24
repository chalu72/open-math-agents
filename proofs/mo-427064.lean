import OMAStatements.S_mo_427064

import Mathlib

/-!
# MathOverflow 427064: the geodesic spray is the only natural rule, up to a constant for each signature

Fix a valid g and write S((g, 0), v) = (a(v), b(v)). Equivariance under the isometries of g (B = 0) and under −1 makes a and b
odd and equivariant. Homogeneity of degree 2 together with oddness and smoothness forces b = 0; homogeneity of degree 1 and
differentiability at 0 make a linear. For a non-null v the map A = (2/q(v))·v (g v)ᵀ − 1 is an isometry of g with A v = v and
A x = −x on the g-orthogonal complement, so a(v) is a multiple of v; comparing v, w and v + e·w for e ∈ {1, 2, 3} gives one
constant c with a = c·id. Equivariance with B = 0 carries this to every metric congruent to g, and equivariance with A = 1,
B = Γ carries it from (g, 0) to (g, Γ): S((g, Γ), v) = (c v, −c Γ(v, v)) = c • geodesic.
-/

namespace Mo427064Corrected
open OMA.S_mo_427064
open scoped ContDiff Matrix.Norms.Elementwise

/-! ### Unfolding lemmas for the statement's definitions -/

theorem p245_eval_apply {n : ℕ} (T : Tensor n) (u v : Vec n) (k : Fin n) :
    eval T u v k = ∑ i : Fin n, ∑ j : Fin n, T k i j * u i * v j := rfl

theorem p245_push_eq {n : ℕ} (A : Mat n) (B : Tensor n) (v : Vec n) (s : Vec n × Vec n) :
    push A B v s = (A.mulVec s.1, A.mulVec s.2 + eval B s.1 v) := rfl

theorem p245_geodesic_eq {n : ℕ} (J : Jet n) (v : Vec n) :
    geodesic (J, v) = (v, -eval J.2 v v) := rfl

theorem p245_eval_zero {n : ℕ} (u v : Vec n) : eval (0 : Tensor n) u v = 0 := by
  funext k
  simp only [p245_eval_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

theorem p245_eval_smul_left {n : ℕ} (T : Tensor n) (c : ℝ) (u v : Vec n) :
    eval T (c • u) v = c • eval T u v := by
  funext k
  simp only [p245_eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem p245_eval_smul_smul {n : ℕ} (T : Tensor n) (t : ℝ) (v : Vec n) :
    eval T (t • v) (t • v) = t ^ 2 • eval T v v := by
  funext k
  simp only [p245_eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### First conjunct: the geodesic spray is admissible -/

theorem p245_geodesic_contDiff (n : ℕ) : ContDiff ℝ ∞ (@geodesic n) := by
  have h : (@geodesic n) = fun z : Jet n × Vec n =>
      (z.2, fun k : Fin n => -∑ i : Fin n, ∑ j : Fin n, z.1.2 k i j * z.2 i * z.2 j) := by
    funext z
    rfl
  rw [h]
  refine ContDiff.prodMk contDiff_snd (contDiff_pi.2 fun k => ContDiff.neg ?_)
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hT : ContDiff ℝ ∞ fun z : Jet n × Vec n => z.1.2 k i j :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin n → ℝ) i).comp
      ((contDiff_apply ℝ (Fin n → Fin n → ℝ) k).comp (contDiff_snd.comp contDiff_fst)))
  have hv : ∀ l : Fin n, ContDiff ℝ ∞ fun z : Jet n × Vec n => z.2 l := fun l =>
    (contDiff_apply ℝ ℝ l).comp contDiff_snd
  exact (hT.mul (hv i)).mul (hv j)

theorem p245_geodesic_admissible (n : ℕ) : Admissible (@geodesic n) := by
  refine ⟨(p245_geodesic_contDiff n).contDiffOn, ?_, ?_⟩
  · intro J K A B _ _ _ _ hpb v
    rw [p245_geodesic_eq, p245_geodesic_eq, p245_push_eq]
    refine Prod.ext rfl ?_
    show -eval J.2 (A.mulVec v) (A.mulVec v) = A.mulVec (-eval K.2 v v) + eval B v v
    rw [Matrix.mulVec_neg, hpb.2 v v]
    abel
  · intro J _ t _ v
    rw [p245_geodesic_eq, p245_geodesic_eq]
    refine Prod.ext rfl ?_
    show -eval J.2 (t • v) (t • v) = t ^ 2 • -eval J.2 v v
    rw [p245_eval_smul_smul, smul_neg]

/-! ### A real-variable lemma: an odd C² function, homogeneous of degree 2, vanishes -/

theorem p245_hom2 (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hh : ∀ t : ℝ, 0 < t → ∀ s : ℝ, φ (t * s) = t ^ 2 * φ s)
    (ho : ∀ s : ℝ, φ (-s) = -φ s) : φ 1 = 0 := by
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.mp hφ 2
  have hd : Differentiable ℝ φ := hφ2.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := hφ2.differentiable_deriv_two
  have h1 : ∀ t : ℝ, 0 < t → ∀ s : ℝ, deriv φ (t * s) = t * deriv φ s := by
    intro t ht s
    have d1 : HasDerivAt (fun x : ℝ => φ (t * x)) (deriv φ (t * s) * (t * 1)) s :=
      HasDerivAt.comp s (hd (t * s)).hasDerivAt ((hasDerivAt_id' s).const_mul t)
    have d2 : HasDerivAt (fun x : ℝ => φ (t * x)) (t ^ 2 * deriv φ s) s := by
      have e : (fun x : ℝ => φ (t * x)) = fun x : ℝ => t ^ 2 * φ x := funext (hh t ht)
      rw [e]
      exact (hd s).hasDerivAt.const_mul (t ^ 2)
    have h := d1.unique d2
    have ht' : t ≠ 0 := ht.ne'
    apply mul_right_cancel₀ ht'
    rw [mul_one] at h
    rw [h]
    ring
  have h2 : ∀ s : ℝ, deriv φ (-s) = deriv φ s := by
    intro s
    have d1 : HasDerivAt (fun x : ℝ => φ (-x)) (deriv φ (-s) * (-1)) s :=
      HasDerivAt.comp s (hd (-s)).hasDerivAt (hasDerivAt_neg' s)
    have d2 : HasDerivAt (fun x : ℝ => φ (-x)) (-deriv φ s) s := by
      have e : (fun x : ℝ => φ (-x)) = fun x : ℝ => -φ x := funext ho
      rw [e]
      exact (hd s).hasDerivAt.neg
    have h := d1.unique d2
    linarith
  have h0 : deriv φ 0 = 0 := by
    have h := h1 2 (by norm_num) 0
    rw [mul_zero] at h
    linarith
  have h3 : ∀ s : ℝ, deriv φ s = |s| * deriv φ 1 := by
    intro s
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have h := h1 (-s) (by linarith) 1
      rw [mul_one, h2] at h
      rw [abs_of_neg hs, h]
    · rw [hs, h0, abs_zero, zero_mul]
    · have h := h1 s hs 1
      rw [mul_one] at h
      rw [abs_of_pos hs, h]
  have h4 : deriv φ 1 = 0 := by
    by_contra hne
    apply not_differentiableAt_abs_zero
    have e : (abs : ℝ → ℝ) = fun s : ℝ => deriv φ s / deriv φ 1 := by
      funext s
      rw [h3 s, mul_div_assoc, div_self hne, mul_one]
    rw [e]
    exact (hd2 0).div_const _
  have h5 : ∀ s : ℝ, deriv φ s = 0 := fun s => by rw [h3, h4, mul_zero]
  have h6 : φ 1 = φ 0 := is_const_of_deriv_eq_zero hd h5 1 0
  have h7 : φ 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    linarith
  rw [h6, h7]

/-! ### The rule on the slice `Γ = 0` of a fixed metric -/

theorem p245_slice_contDiff {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) : ContDiff ℝ ∞ (fun v : Vec n => S ((g, 0), v)) :=
  ContDiffOn.comp_contDiff hS.1 (contDiff_prodMk_right ((g, 0) : Jet n)) (fun _ => hg)

theorem p245_slice_equiv {n : ℕ} (S : Rule n) (hS : Admissible S) (g g' : Mat n)
    (hg : Valid ((g, 0) : Jet n)) (hg' : Valid ((g', 0) : Jet n)) (A : Mat n) (hA : A.det ≠ 0)
    (hAg : g' = A.transpose * g * A) (v : Vec n) :
    S ((g, 0), A.mulVec v) = (A.mulVec (S ((g', 0), v)).1, A.mulVec (S ((g', 0), v)).2) := by
  have hpb : PullsBack A 0 ((g, 0) : Jet n) ((g', 0) : Jet n) := by
    refine ⟨hAg, fun u w => ?_⟩
    show A.mulVec (eval (0 : Tensor n) u w)
      = eval (0 : Tensor n) (A.mulVec u) (A.mulVec w) + eval (0 : Tensor n) u w
    rw [p245_eval_zero, p245_eval_zero, Matrix.mulVec_zero, add_zero]
  have h := hS.2.1 (g, 0) (g', 0) A 0 hg hg' hA (fun _ _ _ => rfl) hpb v
  rw [h, p245_push_eq, p245_eval_zero, add_zero]

theorem p245_slice_neg {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) (v : Vec n) :
    S ((g, 0), -v) = (-(S ((g, 0), v)).1, -(S ((g, 0), v)).2) := by
  have hdet : (-1 : Mat n).det ≠ 0 := by
    rw [Matrix.det_neg, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  have hAg : g = (-1 : Mat n).transpose * g * (-1 : Mat n) := by
    rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
  have h := p245_slice_equiv S hS g g hg hg (-1) hdet hAg v
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec] at h
  exact h

theorem p245_slice_snd {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) (v : Vec n) : (S ((g, 0), v)).2 = 0 := by
  funext k
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => S ((g, 0), s • v)) :=
    (p245_slice_contDiff S hS g hg).comp (contDiff_smul_const v)
  have hc : ContDiff ℝ ∞ (fun s : ℝ => (S ((g, 0), s • v)).2 k) :=
    (contDiff_apply ℝ ℝ k).comp h1.snd
  have hh : ∀ t : ℝ, 0 < t → ∀ s : ℝ,
      (S ((g, 0), (t * s) • v)).2 k = t ^ 2 * (S ((g, 0), s • v)).2 k := by
    intro t ht s
    rw [mul_smul, hS.2.2 (g, 0) hg t ht (s • v)]
    rfl
  have ho : ∀ s : ℝ, (S ((g, 0), (-s) • v)).2 k = -(S ((g, 0), s • v)).2 k := by
    intro s
    rw [neg_smul, p245_slice_neg S hS g hg (s • v)]
    rfl
  have h := p245_hom2 (fun s : ℝ => (S ((g, 0), s • v)).2 k) hc hh ho
  have h' : (S ((g, 0), (1 : ℝ) • v)).2 k = 0 := h
  rw [one_smul] at h'
  exact h'

theorem p245_slice_fst_smul {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) (s : ℝ) (v : Vec n) :
    (S ((g, 0), s • v)).1 = s • (S ((g, 0), v)).1 := by
  have hneg : ∀ w : Vec n, (S ((g, 0), -w)).1 = -(S ((g, 0), w)).1 := fun w => by
    rw [p245_slice_neg S hS g hg w]
  have hpos : ∀ t : ℝ, 0 < t → ∀ w : Vec n, (S ((g, 0), t • w)).1 = t • (S ((g, 0), w)).1 :=
    fun t ht w => by rw [hS.2.2 (g, 0) hg t ht w]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have e : s • v = -((-s) • v) := by rw [neg_smul, neg_neg]
    rw [e, hneg, hpos (-s) (by linarith), neg_smul, neg_neg]
  · have h0 := hneg 0
    rw [neg_zero] at h0
    have h2 : (S ((g, 0), (0 : Vec n))).1 = 0 := by
      funext i
      have hi := congrFun h0 i
      simp only [Pi.neg_apply] at hi
      simp only [Pi.zero_apply]
      linarith
    rw [hs, zero_smul, zero_smul, h2]
  · exact hpos s hs v

theorem p245_slice_fst_add {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) (x y : Vec n) :
    (S ((g, 0), x + y)).1 = (S ((g, 0), x)).1 + (S ((g, 0), y)).1 := by
  have hc : ContDiff ℝ ∞ (fun v : Vec n => (S ((g, 0), v)).1) :=
    (p245_slice_contDiff S hS g hg).fst
  have hD : HasFDerivAt (fun v : Vec n => (S ((g, 0), v)).1)
      (fderiv ℝ (fun v : Vec n => (S ((g, 0), v)).1) 0) 0 :=
    ((hc.differentiable (by simp)) 0).hasFDerivAt
  have key : ∀ v : Vec n,
      fderiv ℝ (fun v : Vec n => (S ((g, 0), v)).1) 0 v = (S ((g, 0), v)).1 := by
    intro v
    have hD' : HasFDerivAt (fun v : Vec n => (S ((g, 0), v)).1)
        (fderiv ℝ (fun v : Vec n => (S ((g, 0), v)).1) 0) ((fun s : ℝ => s • v) 0) := by
      show HasFDerivAt _ _ ((0 : ℝ) • v)
      rw [zero_smul]
      exact hD
    have d0 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).smul_const v
      rwa [one_smul] at h
    have d1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hD' d0
    have d2 : HasDerivAt ((fun v : Vec n => (S ((g, 0), v)).1) ∘ fun s : ℝ => s • v)
        ((S ((g, 0), v)).1) 0 := by
      have e : ((fun v : Vec n => (S ((g, 0), v)).1) ∘ fun s : ℝ => s • v)
          = fun s : ℝ => s • (S ((g, 0), v)).1 :=
        funext fun s => p245_slice_fst_smul S hS g hg s v
      rw [e]
      have h := (hasDerivAt_id' (0 : ℝ)).smul_const ((S ((g, 0), v)).1)
      rwa [one_smul] at h
    exact d1.unique d2
  rw [← key (x + y), ← key x, ← key y, map_add]

/-! ### Reflection-type isometries and eigenvectors -/

theorem p245_reflect {n : ℕ} (g : Mat n) (hsym : g.transpose = g) (v : Vec n)
    (hq : dotProduct v (g.mulVec v) ≠ 0) :
    ∃ A : Mat n, A.det ≠ 0 ∧ g = A.transpose * g * A ∧
      ∀ x : Vec n, A.mulVec x
        = (2 / dotProduct v (g.mulVec v) * dotProduct (g.mulVec v) x) • v - x := by
  obtain ⟨w, hw⟩ : ∃ w : Vec n, w = g.mulVec v := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = dotProduct v w := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 2 / q := ⟨_, rfl⟩
  rw [← hw, ← hqd, ← hcd]
  rw [← hw, ← hqd] at hq
  have hc : c * q = 2 := by rw [hcd]; exact div_mul_cancel₀ 2 hq
  have hwv : dotProduct w v = q := by rw [hqd]; exact dotProduct_comm w v
  have hvg : Matrix.vecMul v g = w := by rw [← Matrix.mulVec_transpose, hsym, hw]
  have hMM : Matrix.vecMulVec v w * Matrix.vecMulVec v w = q • Matrix.vecMulVec v w := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hwv, Matrix.vecMulVec_smul]
  have hNg : Matrix.vecMulVec w v * g = Matrix.vecMulVec w w := by
    rw [Matrix.vecMulVec_mul, hvg]
  have hgM : g * Matrix.vecMulVec v w = Matrix.vecMulVec w w := by
    rw [Matrix.mul_vecMulVec, ← hw]
  have hWM : Matrix.vecMulVec w w * Matrix.vecMulVec v w = q • Matrix.vecMulVec w w := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hwv, Matrix.vecMulVec_smul]
  have h2M : c • (q • Matrix.vecMulVec v w) = (2 : ℝ) • Matrix.vecMulVec v w := by
    rw [smul_smul, hc]
  have h2W : c • (q • Matrix.vecMulVec w w) = (2 : ℝ) • Matrix.vecMulVec w w := by
    rw [smul_smul, hc]
  have hAA : (c • Matrix.vecMulVec v w - 1) * (c • Matrix.vecMulVec v w - 1) = (1 : Mat n) := by
    simp only [sub_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, hMM]
    rw [h2M]
    module
  refine ⟨c • Matrix.vecMulVec v w - 1, Matrix.det_ne_zero_of_left_inverse hAA, ?_, ?_⟩
  · have e1 : (c • Matrix.vecMulVec v w - 1 : Mat n).transpose * g
        = c • Matrix.vecMulVec w w - g := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_vecMulVec, sub_mul, Matrix.smul_mul, hNg, one_mul]
    rw [e1]
    simp only [sub_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, hWM, hgM]
    rw [h2W]
    module
  · intro x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.one_mulVec,
      op_smul_eq_smul, smul_smul]

theorem p245_eigen {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) (v : Vec n) (hq : dotProduct v (g.mulVec v) ≠ 0) :
    ∃ l : ℝ, (S ((g, 0), v)).1 = l • v := by
  obtain ⟨A, hdet, hAg, hAx⟩ := p245_reflect g hg.1 v hq
  have h := p245_slice_equiv S hS g g hg hg A hdet hAg v
  have hv : A.mulVec v = v := by
    rw [hAx v, dotProduct_comm (g.mulVec v) v, div_mul_cancel₀ _ hq, two_smul, add_sub_cancel_right]
  rw [hv] at h
  have h1 : (S ((g, 0), v)).1 = A.mulVec (S ((g, 0), v)).1 := congrArg Prod.fst h
  rw [hAx] at h1
  refine ⟨(2 / dotProduct v (g.mulVec v) * dotProduct (g.mulVec v) (S ((g, 0), v)).1) / 2, ?_⟩
  funext i
  have hi := congrFun h1 i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi / 2

/-! ### Linear algebra: a linear map with all non-null vectors as eigenvectors is a scalar -/

theorem p245_scalar {n : ℕ} (g : Mat n) (a : Vec n → Vec n)
    (hadd : ∀ x y : Vec n, a (x + y) = a x + a y)
    (hsmul : ∀ (s : ℝ) (x : Vec n), a (s • x) = s • a x)
    (heig : ∀ v : Vec n, dotProduct v (g.mulVec v) ≠ 0 → ∃ l : ℝ, a v = l • v)
    (w₀ : Vec n) (hw₀ : dotProduct w₀ (g.mulVec w₀) ≠ 0) :
    ∃ c : ℝ, ∀ v : Vec n, a v = c • v := by
  obtain ⟨c, hc⟩ := heig w₀ hw₀
  refine ⟨c, ?_⟩
  have hw₀ne : w₀ ≠ 0 := by
    intro h0
    apply hw₀
    rw [h0, zero_dotProduct]
  have nonroot : ∀ x : Vec n, ∃ e : ℝ, e ≠ 0 ∧
      dotProduct (x + e • w₀) (g.mulVec (x + e • w₀)) ≠ 0 := by
    intro x
    by_contra hcon0
    have hcon : ∀ e : ℝ, e ≠ 0 → dotProduct (x + e • w₀) (g.mulVec (x + e • w₀)) = 0 :=
      fun e he => by_contra fun hne => hcon0 ⟨e, he, hne⟩
    have expand : ∀ e : ℝ, dotProduct (x + e • w₀) (g.mulVec (x + e • w₀)) =
        dotProduct x (g.mulVec x)
          + e * (dotProduct x (g.mulVec w₀) + dotProduct w₀ (g.mulVec x))
          + e ^ 2 * dotProduct w₀ (g.mulVec w₀) := by
      intro e
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have h1 := hcon 1 one_ne_zero
    have h2 := hcon 2 two_ne_zero
    have h3 := hcon 3 three_ne_zero
    rw [expand] at h1 h2 h3
    apply hw₀
    linear_combination (h1 - 2 * h2 + h3) / 2
  have hnn : ∀ u : Vec n, dotProduct u (g.mulVec u) ≠ 0 → a u = c • u := by
    intro u hu
    obtain ⟨l, hl⟩ := heig u hu
    obtain ⟨e, he, hx⟩ := nonroot u
    obtain ⟨m, hm⟩ := heig (u + e • w₀) hx
    rw [hadd, hsmul, hl, hc] at hm
    have hrel : (l - m) • u = (e * (m - c)) • w₀ := by
      funext i
      have hi := congrFun hm i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    by_cases hlm : l = m
    · rw [hlm, sub_self, zero_smul] at hrel
      have h0 : e * (m - c) = 0 := by
        rcases smul_eq_zero.mp hrel.symm with h | h
        · exact h
        · exact absurd h hw₀ne
      have hmc : m - c = 0 := (mul_eq_zero.mp h0).resolve_left he
      have hmc' : m = c := by linarith
      rw [hl, hlm, hmc']
    · have hu' : u = ((l - m)⁻¹ * (e * (m - c))) • w₀ := by
        rw [← smul_smul, ← hrel, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hlm), one_smul]
      rw [hu', hsmul, hc, smul_comm]
  intro v
  obtain ⟨e, he, hx⟩ := nonroot v
  have h1 := hnn (v + e • w₀) hx
  rw [hadd, hsmul, hc] at h1
  funext i
  have hi := congrFun h1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

theorem p245_nonnull_or {n : ℕ} (g : Mat n) (hsym : g.transpose = g) (hdet : g.det ≠ 0) :
    (∃ w : Vec n, dotProduct w (g.mulVec w) ≠ 0) ∨ ∀ x : Vec n, x = 0 := by
  by_cases h0 : ∃ w : Vec n, dotProduct w (g.mulVec w) ≠ 0
  · exact Or.inl h0
  · right
    have h : ∀ w : Vec n, dotProduct w (g.mulVec w) = 0 :=
      fun w => by_contra fun hne => h0 ⟨w, hne⟩
    have hsymm : ∀ x y : Vec n, dotProduct x (g.mulVec y) = dotProduct y (g.mulVec x) := by
      intro x y
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    have hpol : ∀ x y : Vec n, dotProduct x (g.mulVec y) = 0 := by
      intro x y
      have h1 := h (x + y)
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
      rw [h x, h y, hsymm y x] at h1
      linarith
    intro x
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    rw [← dotProduct_self_eq_zero]
    exact hpol _ _

theorem p245_slice {n : ℕ} (S : Rule n) (hS : Admissible S) (g : Mat n)
    (hg : Valid ((g, 0) : Jet n)) : ∃ c : ℝ, ∀ v : Vec n, S ((g, 0), v) = (c • v, 0) := by
  rcases p245_nonnull_or g hg.1 hg.2.1 with ⟨w₀, hw₀⟩ | hsub
  · obtain ⟨c, hc⟩ := p245_scalar g (fun v : Vec n => (S ((g, 0), v)).1)
      (p245_slice_fst_add S hS g hg) (fun s x => p245_slice_fst_smul S hS g hg s x)
      (fun v hv => p245_eigen S hS g hg v hv) w₀ hw₀
    exact ⟨c, fun v => Prod.ext (hc v) (p245_slice_snd S hS g hg v)⟩
  · exact ⟨0, fun v => Prod.ext ((hsub _).trans (hsub _).symm) ((hsub _).trans (hsub _).symm)⟩

/-! ### Transfer inside the congruence class and reduction of general `Γ` -/

theorem p245_mulVec_inj {n : ℕ} (A : Mat n) (hA : A.det ≠ 0) (x y : Vec n)
    (h : A.mulVec x = A.mulVec y) : x = y := by
  have h0 : A.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hA h0)

theorem p245_general {n : ℕ} (S : Rule n) (hS : Admissible S) (g₀ : Mat n)
    (hg₀ : Valid ((g₀, 0) : Jet n)) (c : ℝ) (hc : ∀ v : Vec n, S ((g₀, 0), v) = (c • v, 0))
    (J : Jet n) (hJ : Valid J) (A : Mat n) (hA : A.det ≠ 0)
    (hJA : J.1 = A.transpose * g₀ * A) (v : Vec n) : S (J, v) = c • geodesic (J, v) := by
  have hJ0 : Valid ((J.1, 0) : Jet n) := ⟨hJ.1, hJ.2.1, fun _ _ _ => rfl⟩
  have h7 : ∀ x : Vec n, S ((J.1, 0), x) = (c • x, 0) := by
    intro x
    have h := p245_slice_equiv S hS g₀ J.1 hg₀ hJ0 A hA hJA x
    rw [hc] at h
    have ha : A.mulVec (S ((J.1, 0), x)).1 = A.mulVec (c • x) := by
      rw [Matrix.mulVec_smul]
      exact (congrArg Prod.fst h).symm
    have hb : A.mulVec (S ((J.1, 0), x)).2 = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact (congrArg Prod.snd h).symm
    exact Prod.ext (p245_mulVec_inj A hA _ _ ha) (p245_mulVec_inj A hA _ _ hb)
  have hpb : PullsBack (1 : Mat n) J.2 ((J.1, 0) : Jet n) J := by
    refine ⟨?_, fun u w => ?_⟩
    · show J.1 = (1 : Mat n).transpose * J.1 * 1
      rw [Matrix.transpose_one, one_mul, mul_one]
    · show (1 : Mat n).mulVec (eval J.2 u w)
        = eval (0 : Tensor n) ((1 : Mat n).mulVec u) ((1 : Mat n).mulVec w) + eval J.2 u w
      rw [Matrix.one_mulVec, p245_eval_zero, zero_add]
  have hdet1 : (1 : Mat n).det ≠ 0 := by
    rw [Matrix.det_one]
    exact one_ne_zero
  have h8 := hS.2.1 (J.1, 0) J 1 J.2 hJ0 hJ hdet1 hJ.2.2 hpb v
  rw [Matrix.one_mulVec, h7, p245_push_eq, Matrix.one_mulVec, Matrix.one_mulVec] at h8
  have ha : (S (J, v)).1 = c • v := (congrArg Prod.fst h8).symm
  have hb : (S (J, v)).2 + eval J.2 (S (J, v)).1 v = 0 := (congrArg Prod.snd h8).symm
  rw [ha, p245_eval_smul_left] at hb
  rw [p245_geodesic_eq]
  refine Prod.ext ha ?_
  show (S (J, v)).2 = c • -eval J.2 v v
  rw [smul_neg]
  exact eq_neg_of_add_eq_zero_left hb

theorem p245_congr_valid {n : ℕ} (g₀ g' A : Mat n) (hA : A.det ≠ 0)
    (h : g' = A.transpose * g₀ * A) (hsym : g'.transpose = g') (hdet : g'.det ≠ 0) :
    g₀.transpose = g₀ ∧ g₀.det ≠ 0 := by
  constructor
  · have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
    have hUT : IsUnit A.transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hA
    have h3 := hsym
    rw [h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← mul_assoc] at h3
    exact hUT.mul_left_cancel (hU.mul_right_cancel h3)
  · intro h0
    apply hdet
    rw [h, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]

end Mo427064Corrected

open scoped ContDiff Matrix.Norms.Elementwise in
open OMA.S_mo_427064 Mo427064Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_427064.main := by
  refine ⟨p245_geodesic_admissible, ?_⟩
  intro S hS n g₀
  by_cases hv : g₀.transpose = g₀ ∧ g₀.det ≠ 0
  · have hg₀ : Valid ((g₀, 0) : Jet n) := ⟨hv.1, hv.2, fun _ _ _ => rfl⟩
    obtain ⟨c, hc⟩ := p245_slice (S n) (hS n) g₀ hg₀
    exact ⟨c, fun J hJ ⟨A, hA, hJA⟩ v =>
      p245_general (S n) (hS n) g₀ hg₀ c hc J hJ A hA hJA v⟩
  · refine ⟨0, fun J hJ ⟨A, hA, hJA⟩ v => ?_⟩
    exact absurd (p245_congr_valid g₀ J.1 A hA hJA hJ.1 hJ.2.1) hv
