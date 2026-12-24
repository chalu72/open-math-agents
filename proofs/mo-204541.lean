import OMAStatements.S_mo_204541

import Mathlib

/-!
# MathOverflow 204541 with the repaired sensitivity: c = 2 works (Huang's theorem)

Cube points are `p229_pt m x` for `x : Fin n → Bool`; T corresponds to a Boolean function g, and s is the largest
number of cube neighbours in the other class (`p229_sens_lower`: both `sensitivity` numbers are at least the count at
any point).

1. Interpolation (`p229_interp`): g = Σ_I c_I χ_I on the cube, χ_I the character of a coordinate set I, and the
   indicator of T is a polynomial P in x_i/m of degree D = max{|I| : c_I ≠ 0}. `C a + P` and `C b + (1 − P)` fit, so by
   minimality max(deg F, deg G) ≤ D (`p229_deg_F`, `p229_deg_G`).
2. Huang's theorem for a coordinate set I (`p229_huang`): the signed adjacency operator `p229_A I` satisfies
   A(A v) = |I|·v and anticommutes with multiplication by χ_I, so the eigenspace of √|I| has half the dimension; a set
   W with more than half of the points carries an eigenvector supported on W (`p229_eigvec`), and its largest entry has
   at least √|I| neighbours in W along I.
3. Gotsman–Linial (`p229_GL`): if c_I ≠ 0, the function g·χ_I has non-zero sum, one of its two level sets has more
   than half of the points, and a point with √|I| neighbours along I in that level set has at least √|I| sensitive
   coordinates of g. Hence D ≤ s².
4. `disproof`: c = 2, (max deg F, deg G) ≤ D ≤ s² = s ^ (2 : ℝ).

The argument of step 2 is Huang's, as presented in Mathlib's `Archive/Sensitivity.lean`; the formulation here (an
operator for a coordinate subset, no recursion on the dimension) is different.
-/

namespace Mo204541Corrected
open OMA.S_mo_204541

-- ===== shared auxiliary definitions (complete) =====
-- The Boolean cube is `Fin n → Bool`; a set of coordinates is `I : Finset (Fin n)`.

-- the sign of a Boolean: true ↦ 1, false ↦ -1
noncomputable def p229_sg (b : Bool) : ℝ := if b then 1 else -1

-- flip the coordinate i
def p229_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

-- the character of the coordinate set I
noncomputable def p229_chi {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ I, p229_sg (x i)

-- Huang's signed adjacency operator restricted to the coordinates in I:
-- (A v)(x) = sum over i ∈ I of (product of the signs of x at the coordinates of I below i) * v (x with i flipped)
noncomputable def p229_A {n : ℕ} (I : Finset (Fin n)) (v : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => ∑ i ∈ I, p229_chi (I.filter (fun j => j < i)) x * v (p229_flip x i)

-- the point of the real cube `cube n m` that belongs to a Boolean point
noncomputable def p229_pt {n : ℕ} (m : ℝ) (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => p229_sg (x i) * m

-- the (unnormalised) Fourier coefficient of the Boolean function g at I
noncomputable def p229_W {n : ℕ} (g : (Fin n → Bool) → Bool) (I : Finset (Fin n)) : ℝ :=
  ∑ x : Fin n → Bool, (if g x then p229_chi I x else 0)

-- the number of sensitive coordinates of g at x
def p229_cnt {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => g (p229_flip x i) ≠ g x)).card

-- ===== MODULE M1 signs, flips, characters of the Boolean cube
-- uses: nothing. interface: p229_sg_mul_self, p229_sg_not, p229_flip_apply_self, p229_flip_apply_ne, p229_flip_flip,
--   p229_flip_comm, p229_flip_ne, p229_chi_flip_mem, p229_chi_flip_not_mem, p229_chi_mul_self, p229_abs_chi,
--   p229_sum_chi, p229_chi_orth

theorem p229_sg_true : p229_sg true = 1 := if_pos rfl

theorem p229_sg_false : p229_sg false = -1 := if_neg Bool.false_ne_true

theorem p229_sg_mul_self (b : Bool) : p229_sg b * p229_sg b = 1 := by
  cases b
  · rw [p229_sg_false]
    norm_num
  · rw [p229_sg_true]
    norm_num

theorem p229_sg_not (b : Bool) : p229_sg (!b) = -p229_sg b := by
  cases b
  · rw [Bool.not_false, p229_sg_true, p229_sg_false, neg_neg]
  · rw [Bool.not_true, p229_sg_true, p229_sg_false]

theorem p229_flip_apply_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) : p229_flip x i i = !(x i) := by
  unfold p229_flip
  exact Function.update_self _ _ _

theorem p229_flip_apply_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) : p229_flip x i j = x j := by
  unfold p229_flip
  exact Function.update_of_ne h _ _

theorem p229_flip_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : p229_flip (p229_flip x i) i = x := by
  funext j
  by_cases h : j = i
  · rw [h, p229_flip_apply_self (p229_flip x i) i, p229_flip_apply_self x i, Bool.not_not]
  · rw [p229_flip_apply_ne (p229_flip x i) h, p229_flip_apply_ne x h]

theorem p229_flip_comm {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    p229_flip (p229_flip x i) j = p229_flip (p229_flip x j) i := by
  by_cases hij : i = j
  · subst hij
    rfl
  funext k
  by_cases hki : k = i
  · rw [hki, p229_flip_apply_ne (p229_flip x i) hij, p229_flip_apply_self x i,
      p229_flip_apply_self (p229_flip x j) i, p229_flip_apply_ne x hij]
  · by_cases hkj : k = j
    · rw [hkj, p229_flip_apply_self (p229_flip x i) j, p229_flip_apply_ne x (Ne.symm hij),
        p229_flip_apply_ne (p229_flip x j) (Ne.symm hij), p229_flip_apply_self x j]
    · rw [p229_flip_apply_ne (p229_flip x i) hkj, p229_flip_apply_ne x hki,
        p229_flip_apply_ne (p229_flip x j) hki, p229_flip_apply_ne x hkj]

theorem p229_flip_ne {n : ℕ} (x : Fin n → Bool) (i : Fin n) : p229_flip x i ≠ x := by
  intro h
  have h1 : (!(x i)) = x i := by
    rw [← p229_flip_apply_self x i, h]
  revert h1
  cases x i <;> decide

theorem p229_chi_flip_mem {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) {i : Fin n} (hi : i ∈ I) :
    p229_chi I (p229_flip x i) = -p229_chi I x := by
  have h1 : ∏ j ∈ I, p229_sg (p229_flip x i j) =
      p229_sg (p229_flip x i i) * ∏ j ∈ I.erase i, p229_sg (p229_flip x i j) :=
    (Finset.mul_prod_erase I (fun j => p229_sg (p229_flip x i j)) hi).symm
  have h2 : ∏ j ∈ I, p229_sg (x j) = p229_sg (x i) * ∏ j ∈ I.erase i, p229_sg (x j) :=
    (Finset.mul_prod_erase I (fun j => p229_sg (x j)) hi).symm
  have h3 : ∏ j ∈ I.erase i, p229_sg (p229_flip x i j) = ∏ j ∈ I.erase i, p229_sg (x j) :=
    Finset.prod_congr rfl (fun j hj => by rw [p229_flip_apply_ne x (Finset.ne_of_mem_erase hj)])
  show ∏ j ∈ I, p229_sg (p229_flip x i j) = -∏ j ∈ I, p229_sg (x j)
  rw [h1, h2, h3, p229_flip_apply_self x i, p229_sg_not, neg_mul]

theorem p229_chi_flip_not_mem {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) {i : Fin n} (hi : i ∉ I) :
    p229_chi I (p229_flip x i) = p229_chi I x := by
  show ∏ j ∈ I, p229_sg (p229_flip x i j) = ∏ j ∈ I, p229_sg (x j)
  exact Finset.prod_congr rfl
    (fun j hj => by rw [p229_flip_apply_ne x (ne_of_mem_of_not_mem hj hi)])

theorem p229_chi_mul_self {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) : p229_chi I x * p229_chi I x = 1 := by
  show (∏ j ∈ I, p229_sg (x j)) * (∏ j ∈ I, p229_sg (x j)) = 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => p229_sg_mul_self (x j))

theorem p229_abs_chi {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) : |p229_chi I x| = 1 := by
  rcases mul_self_eq_one_iff.mp (p229_chi_mul_self I x) with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

theorem p229_sum_chi {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) :
    ∑ x : Fin n → Bool, p229_chi I x = 0 := by
  obtain ⟨i, hi⟩ := hI
  have hinv : Function.Involutive (fun x : Fin n → Bool => p229_flip x i) := fun x => p229_flip_flip x i
  have h1 : ∑ x : Fin n → Bool, p229_chi I (p229_flip x i) = ∑ x : Fin n → Bool, p229_chi I x :=
    Equiv.sum_comp (Function.Involutive.toPerm _ hinv) (fun x => p229_chi I x)
  have h2 : ∑ x : Fin n → Bool, p229_chi I (p229_flip x i) = -∑ x : Fin n → Bool, p229_chi I x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => p229_chi_flip_mem I x hi)
  linarith

theorem p229_chi_orth {n : ℕ} (x y : Fin n → Bool) :
    ∑ I : Finset (Fin n), p229_chi I x * p229_chi I y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∑ I : Finset (Fin n), p229_chi I x * p229_chi I y =
      ∏ i : Fin n, (1 + p229_sg (x i) * p229_sg (y i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    show (∏ j ∈ I, p229_sg (x j)) * (∏ j ∈ I, p229_sg (y j)) = ∏ j ∈ I, p229_sg (x j) * p229_sg (y j)
    rw [Finset.prod_mul_distrib]
  rw [h1]
  by_cases hxy : x = y
  · rw [if_pos hxy, hxy]
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 + p229_sg (y i) * p229_sg (y i) = (2 : ℝ) := by
      intro i _
      rw [p229_sg_mul_self]
      norm_num
    rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hyi : y i = !(x i) := by
      revert hi
      cases x i <;> cases y i <;> decide
    rw [hyi, p229_sg_not, mul_neg, p229_sg_mul_self]
    norm_num

-- ===== MODULE M2 the operator A: linear, A (A v) = |I| v, anticommutes with multiplication by chi I
-- uses: M1. interface: p229_A_add, p229_A_smul, p229_A_sq, p229_A_chi, p229_A_abs_le

theorem p229_A_add {n : ℕ} (I : Finset (Fin n)) (v w : (Fin n → Bool) → ℝ) :
    p229_A I (v + w) = p229_A I v + p229_A I w := by
  funext x
  simp only [p229_A, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem p229_A_smul {n : ℕ} (I : Finset (Fin n)) (c : ℝ) (v : (Fin n → Bool) → ℝ) :
    p229_A I (c • v) = c • p229_A I v := by
  funext x
  simp only [p229_A, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem p229_A_sq {n : ℕ} (I : Finset (Fin n)) (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    p229_A I (p229_A I v) x = (I.card : ℝ) * v x := by
  have hlt : ∀ i ∈ I, ∀ j ∈ I, i < j →
      p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < j)) (p229_flip x i) * v (p229_flip (p229_flip x i) j)) +
        p229_chi (I.filter (fun k => k < j)) x *
          (p229_chi (I.filter (fun k => k < i)) (p229_flip x j) * v (p229_flip (p229_flip x j) i)) = 0 := by
    intro i hi j hj hij
    have h1 : p229_chi (I.filter (fun k => k < j)) (p229_flip x i) = -p229_chi (I.filter (fun k => k < j)) x :=
      p229_chi_flip_mem _ x (Finset.mem_filter.mpr ⟨hi, hij⟩)
    have h2 : p229_chi (I.filter (fun k => k < i)) (p229_flip x j) = p229_chi (I.filter (fun k => k < i)) x :=
      p229_chi_flip_not_mem _ x (fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.mpr hij.le))
    rw [h1, h2, p229_flip_comm x j i]
    ring
  have hdiag : ∀ i : Fin n,
      p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < i)) (p229_flip x i) * v (p229_flip (p229_flip x i) i)) = v x := by
    intro i
    have h2 : p229_chi (I.filter (fun k => k < i)) (p229_flip x i) = p229_chi (I.filter (fun k => k < i)) x :=
      p229_chi_flip_not_mem _ x (fun h => absurd (Finset.mem_filter.mp h).2 (lt_irrefl i))
    rw [h2, p229_flip_flip, ← mul_assoc, p229_chi_mul_self, one_mul]
  have hu : ∀ i ∈ I, ∀ j ∈ I,
      (p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < j)) (p229_flip x i) * v (p229_flip (p229_flip x i) j)) -
          (if i = j then v x else 0)) +
        (p229_chi (I.filter (fun k => k < j)) x *
          (p229_chi (I.filter (fun k => k < i)) (p229_flip x j) * v (p229_flip (p229_flip x j) i)) -
          (if j = i then v x else 0)) = 0 := by
    intro i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (ne_of_lt h), if_neg (ne_of_gt h), sub_zero, sub_zero]
      exact hlt i hi j hj h
    · subst h
      rw [if_pos rfl, hdiag i]
      ring
    · rw [if_neg (ne_of_gt h), if_neg (ne_of_lt h), sub_zero, sub_zero, add_comm]
      exact hlt j hj i hi h
  have hS : ∑ i ∈ I, ∑ j ∈ I,
      (p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < j)) (p229_flip x i) * v (p229_flip (p229_flip x i) j)) -
          (if i = j then v x else 0)) = 0 := by
    have h2 := Finset.sum_comm (s := I) (t := I) (f := fun i j =>
      (p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < j)) (p229_flip x i) * v (p229_flip (p229_flip x i) j)) -
          (if i = j then v x else 0)))
    have h3 : ∑ i ∈ I, ∑ j ∈ I,
        ((p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < j)) (p229_flip x i) * v (p229_flip (p229_flip x i) j)) -
          (if i = j then v x else 0)) +
        (p229_chi (I.filter (fun k => k < j)) x *
          (p229_chi (I.filter (fun k => k < i)) (p229_flip x j) * v (p229_flip (p229_flip x j) i)) -
          (if j = i then v x else 0))) = 0 :=
      Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => hu i hi j hj))
    simp only [Finset.sum_add_distrib] at h3
    linarith
  have hE : p229_A I (p229_A I v) x = ∑ i ∈ I, ∑ j ∈ I,
      ((p229_chi (I.filter (fun k => k < i)) x *
          (p229_chi (I.filter (fun k => k < j)) (p229_flip x i) * v (p229_flip (p229_flip x i) j)) -
          (if i = j then v x else 0)) + (if i = j then v x else 0)) := by
    simp only [p229_A, Finset.mul_sum, sub_add_cancel]
  rw [hE]
  simp only [Finset.sum_add_distrib, hS, zero_add, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl (fun i hi => if_pos hi), Finset.sum_const, nsmul_eq_mul]

theorem p229_A_chi {n : ℕ} (I : Finset (Fin n)) (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    p229_A I (fun y => p229_chi I y * v y) x = -(p229_chi I x * p229_A I v x) := by
  simp only [p229_A]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [p229_chi_flip_mem I x hi]
  ring

theorem p229_A_abs_le {n : ℕ} (I : Finset (Fin n)) (v : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    |p229_A I v x| ≤ ∑ i ∈ I, |v (p229_flip x i)| := by
  simp only [p229_A]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_mul, p229_abs_chi, one_mul]

-- ===== MODULE M3 Huang's theorem, own formulation (for a coordinate subset I, no recursion on the dimension)
-- The mathematical argument (A * A = |I|, an eigenvector for sqrt |I| supported in H by a dimension count, the entry
-- of maximal absolute value) is the one of H. Huang / D. Knuth as formalised in Mathlib's Archive/Sensitivity.lean
-- (authors Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis, Patrick Massot; Apache 2.0
-- licence). No code of that file is copied; definitions, statements and proofs here are different.
-- uses: M2 (p229_A_add, p229_A_smul, p229_A_sq, p229_A_chi, p229_A_abs_le), M1 (p229_chi_mul_self).
-- interface: p229_eigvec, p229_huang

theorem p229_eigvec {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) (H : Finset (Fin n → Bool))
    (hH : 2 ^ n < 2 * H.card) :
    ∃ v : (Fin n → Bool) → ℝ, v ≠ 0 ∧ (∀ x, x ∉ H → v x = 0) ∧
      ∀ x, p229_A I v x = Real.sqrt (I.card : ℝ) * v x := by
  classical
  have hd : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  have hrr : Real.sqrt (I.card : ℝ) * Real.sqrt (I.card : ℝ) = (I.card : ℝ) := Real.mul_self_sqrt hd.le
  let L : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ((Fin n → Bool) → ℝ) :=
    { toFun := p229_A I
      map_add' := p229_A_add I
      map_smul' := fun c v => p229_A_smul I c v }
  let Dm : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ((Fin n → Bool) → ℝ) :=
    { toFun := fun v y => p229_chi I y * v y
      map_add' := fun v w => by funext y; simp only [Pi.add_apply, mul_add]
      map_smul' := fun c v => by
        funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hLL : ∀ v, L (L v) = (I.card : ℝ) • v := fun v => by funext x; exact p229_A_sq I v x
  have hLD : ∀ v, L (Dm v) = -Dm (L v) := fun v => by funext x; exact p229_A_chi I v x
  have hrange : LinearMap.range (L + Real.sqrt (I.card : ℝ) • LinearMap.id) ≤
      LinearMap.ker (L - Real.sqrt (I.card : ℝ) • LinearMap.id) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    have e1 : L (L v + Real.sqrt (I.card : ℝ) • v) = (I.card : ℝ) • v + Real.sqrt (I.card : ℝ) • L v := by
      rw [map_add, map_smul, hLL]
    funext x
    have e2 := congrFun e1 x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e2 ⊢
    rw [e2]
    linear_combination (-(v x)) * hrr
  have hDker : ∀ v ∈ LinearMap.ker (L + Real.sqrt (I.card : ℝ) • LinearMap.id),
      Dm v ∈ LinearMap.ker (L - Real.sqrt (I.card : ℝ) • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
    have hv' : L v = -(Real.sqrt (I.card : ℝ) • v) := eq_neg_of_add_eq_zero_left hv
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hLD, hv', map_neg, map_smul,
      neg_neg, sub_self]
  have hDinj : Function.Injective Dm := by
    intro v w h
    funext y
    have h1 : p229_chi I y * v y = p229_chi I y * w y := congrFun h y
    have hc : p229_chi I y ≠ 0 := by
      intro h0
      have h2 := p229_chi_mul_self I y
      rw [h0, mul_zero] at h2
      exact zero_ne_one h2
    exact mul_left_cancel₀ hc h1
  have h1 : Module.finrank ℝ (LinearMap.ker (L + Real.sqrt (I.card : ℝ) • LinearMap.id)) ≤
      Module.finrank ℝ (LinearMap.ker (L - Real.sqrt (I.card : ℝ) • LinearMap.id)) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := Dm.restrict hDker) ?_
    intro a b hab
    apply Subtype.ext
    apply hDinj
    have h2 := congrArg Subtype.val hab
    simpa only [LinearMap.coe_restrict_apply] using h2
  have h2 : Module.finrank ℝ (LinearMap.range (L + Real.sqrt (I.card : ℝ) • LinearMap.id)) +
      Module.finrank ℝ (LinearMap.ker (L + Real.sqrt (I.card : ℝ) • LinearMap.id)) = 2 ^ n := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : Module.finrank ℝ (LinearMap.range (L + Real.sqrt (I.card : ℝ) • LinearMap.id)) ≤
      Module.finrank ℝ (LinearMap.ker (L - Real.sqrt (I.card : ℝ) • LinearMap.id)) :=
    Submodule.finrank_mono hrange
  have h4 : Module.finrank ℝ ({x // x ∉ H} → ℝ) = 2 ^ n - H.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h5 : LinearMap.ker ((LinearMap.funLeft ℝ ℝ (Subtype.val : {x // x ∉ H} → (Fin n → Bool))).comp
      (LinearMap.ker (L - Real.sqrt (I.card : ℝ) • LinearMap.id)).subtype) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [h4]
    have hpos : 0 < 2 ^ n := Nat.pos_of_ne_zero (pow_ne_zero n (by norm_num))
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h5
  refine ⟨w.1, fun h => hw0 (Subtype.ext h), ?_, ?_⟩
  · intro x hx
    exact congrFun (LinearMap.mem_ker.mp hw) ⟨x, hx⟩
  · intro x
    have h6 := congrFun (LinearMap.mem_ker.mp w.2) x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h6
    exact sub_eq_zero.mp h6

theorem p229_huang {n : ℕ} (I : Finset (Fin n)) (H : Finset (Fin n → Bool)) (hH : 2 ^ n < 2 * H.card) :
    ∃ x ∈ H, I.card ≤ ((I.filter (fun i => p229_flip x i ∈ H)).card) ^ 2 := by
  classical
  have hHne : H.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.card_empty, mul_zero] at hH
    exact absurd hH (Nat.not_lt_zero _)
  rcases I.eq_empty_or_nonempty with rfl | hI
  · obtain ⟨x, hx⟩ := hHne
    exact ⟨x, hx, by rw [Finset.card_empty]; exact Nat.zero_le _⟩
  obtain ⟨v, hv0, hvH, hAv⟩ := p229_eigvec I hI H hH
  obtain ⟨x, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun y => |v y|) Finset.univ_nonempty
  have hpos : 0 < |v x| := by
    by_contra hcon
    apply hv0
    funext y
    exact abs_nonpos_iff.mp ((hmax y (Finset.mem_univ y)).trans (not_lt.mp hcon))
  have hxH : x ∈ H := by
    by_contra hx
    rw [hvH x hx, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨x, hxH, ?_⟩
  have hb : Real.sqrt (I.card : ℝ) * |v x| ≤
      ((I.filter (fun i => p229_flip x i ∈ H)).card : ℝ) * |v x| := by
    calc Real.sqrt (I.card : ℝ) * |v x| = |p229_A I v x| := by
          rw [hAv x, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ i ∈ I, |v (p229_flip x i)| := p229_A_abs_le I v x
      _ = ∑ i ∈ I.filter (fun i => p229_flip x i ∈ H), |v (p229_flip x i)| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : p229_flip x i ∈ H
          · rw [if_pos h]
          · rw [if_neg h, hvH _ h, abs_zero]
      _ ≤ ∑ i ∈ I.filter (fun i => p229_flip x i ∈ H), |v x| :=
          Finset.sum_le_sum (fun i _ => hmax _ (Finset.mem_univ _))
      _ = ((I.filter (fun i => p229_flip x i ∈ H)).card : ℝ) * |v x| := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc : Real.sqrt (I.card : ℝ) ≤ ((I.filter (fun i => p229_flip x i ∈ H)).card : ℝ) :=
    le_of_mul_le_mul_right hb hpos
  have hfin : (I.card : ℝ) ≤ ((I.filter (fun i => p229_flip x i ∈ H)).card : ℝ) ^ 2 := by
    calc (I.card : ℝ) = Real.sqrt (I.card : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ ((I.filter (fun i => p229_flip x i ∈ H)).card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  exact_mod_cast hfin

-- ===== MODULE M4 interpolation: a polynomial of degree ≤ D with the values of g on the real cube
-- uses: M1 (p229_chi_orth). interface: p229_interp

theorem p229_interp {n : ℕ} (m : ℝ) (hm : m ≠ 0) (g : (Fin n → Bool) → Bool) (D : ℕ)
    (hD : ∀ I : Finset (Fin n), p229_W g I ≠ 0 → I.card ≤ D) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ D ∧
      ∀ x : Fin n → Bool, MvPolynomial.eval (p229_pt m x) P = if g x then 1 else 0 := by
  classical
  refine ⟨∑ I : Finset (Fin n),
    MvPolynomial.C (p229_W g I / ((2 : ℝ) ^ n * m ^ I.card)) * ∏ i ∈ I, MvPolynomial.X i, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le (fun I _ => ?_)
    by_cases hW : p229_W g I = 0
    · rw [hW, zero_div, MvPolynomial.C_0, zero_mul, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
      exact hD I hW
  · intro y
    have h1 : ∀ I : Finset (Fin n), MvPolynomial.eval (p229_pt m y)
        (MvPolynomial.C (p229_W g I / ((2 : ℝ) ^ n * m ^ I.card)) * ∏ i ∈ I, MvPolynomial.X i) =
        p229_W g I * p229_chi I y / (2 : ℝ) ^ n := by
      intro I
      have hmk : m ^ I.card ≠ 0 := pow_ne_zero _ hm
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
      simp only [MvPolynomial.eval_X, p229_pt, Finset.prod_mul_distrib, Finset.prod_const]
      unfold p229_chi
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h2n hmk) h2n]
      ring
    have h2 : ∀ x : Fin n → Bool,
        ∑ I : Finset (Fin n), (if g x then p229_chi I x else 0) * p229_chi I y =
          if g x then (if x = y then (2 : ℝ) ^ n else 0) else 0 := by
      intro x
      by_cases hx : g x = true
      · simp only [if_pos hx]
        exact p229_chi_orth x y
      · simp only [if_neg hx, zero_mul, Finset.sum_const_zero]
    have h3 : ∑ I : Finset (Fin n), p229_W g I * p229_chi I y = if g y then (2 : ℝ) ^ n else 0 := by
      simp only [p229_W, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_eq_single y]
      · simp only [if_true]
      · intro x _ hxy
        simp only [hxy, if_false, ite_self]
      · intro h
        exact absurd (Finset.mem_univ y) h
    rw [map_sum, Finset.sum_congr rfl (fun I _ => h1 I), ← Finset.sum_div, h3]
    by_cases hy : g y = true
    · rw [if_pos hy, if_pos hy]
      exact div_self (pow_ne_zero _ (by norm_num))
    · rw [if_neg hy, if_neg hy, zero_div]

-- ===== MODULE M5 Gotsman-Linial step: a non-zero Fourier coefficient at I gives a point x with |I| ≤ (cnt g x)^2
-- uses: M1 (p229_chi_flip_mem, p229_sum_chi, p229_chi_mul_self), M3 (p229_huang). interface: p229_GL

theorem p229_GL {n : ℕ} (g : (Fin n → Bool) → Bool) (I : Finset (Fin n)) (hW : p229_W g I ≠ 0) :
    ∃ x : Fin n → Bool, I.card ≤ (p229_cnt g x) ^ 2 := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨fun _ => true, by rw [Finset.card_empty]; exact Nat.zero_le _⟩
  have he1 : ∀ x : Fin n → Bool, (if g x then (1 : ℝ) else -1) * p229_chi I x = 1 ∨
      (if g x then (1 : ℝ) else -1) * p229_chi I x = -1 := by
    intro x
    have h := mul_self_eq_one_iff.mp (p229_chi_mul_self I x)
    by_cases hx : g x = true
    · rw [if_pos hx, one_mul]
      exact h
    · rw [if_neg hx, neg_one_mul, neg_eq_iff_eq_neg, neg_inj]
      exact h.symm
  have hsum : ∑ x : Fin n → Bool, (if g x then (1 : ℝ) else -1) * p229_chi I x = 2 * p229_W g I := by
    have h : ∀ x : Fin n → Bool, (if g x then (1 : ℝ) else -1) * p229_chi I x =
        2 * (if g x then p229_chi I x else 0) - p229_chi I x := by
      intro x
      by_cases hx : g x = true
      · rw [if_pos hx, if_pos hx]
        ring
      · rw [if_neg hx, if_neg hx]
        ring
    rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib, ← Finset.mul_sum, p229_sum_chi I hI,
      sub_zero]
    rfl
  have hkey : ∀ (x : Fin n → Bool) (i : Fin n), i ∈ I →
      (if g (p229_flip x i) then (1 : ℝ) else -1) * p229_chi I (p229_flip x i) =
        (if g x then (1 : ℝ) else -1) * p229_chi I x → g (p229_flip x i) ≠ g x := by
    intro x i hi heq hg
    rw [hg, p229_chi_flip_mem I x hi] at heq
    rcases he1 x with h | h
    · rw [mul_neg, h] at heq
      norm_num at heq
    · rw [mul_neg, h] at heq
      norm_num at heq
  have hfin : ∀ H' : Finset (Fin n → Bool),
      (∀ y ∈ H', ∀ z ∈ H', (if g y then (1 : ℝ) else -1) * p229_chi I y =
        (if g z then (1 : ℝ) else -1) * p229_chi I z) →
      2 ^ n < 2 * H'.card → ∃ x : Fin n → Bool, I.card ≤ (p229_cnt g x) ^ 2 := by
    intro H' hH' hlt
    obtain ⟨x, hx, hle⟩ := p229_huang I H' hlt
    refine ⟨x, hle.trans (Nat.pow_le_pow_left (Finset.card_le_card ?_) 2)⟩
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hkey x i hi.1 (hH' _ hi.2 _ hx)⟩
  have hc1 : ∀ x : Fin n → Bool, (if g x then (1 : ℝ) else -1) * p229_chi I x =
      (if (if g x then (1 : ℝ) else -1) * p229_chi I x = 1 then (1 : ℝ) else 0) -
      (if (if g x then (1 : ℝ) else -1) * p229_chi I x = -1 then (1 : ℝ) else 0) := by
    intro x
    rcases he1 x with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hc2 : ∀ x : Fin n → Bool, (1 : ℝ) =
      (if (if g x then (1 : ℝ) else -1) * p229_chi I x = 1 then (1 : ℝ) else 0) +
      (if (if g x then (1 : ℝ) else -1) * p229_chi I x = -1 then (1 : ℝ) else 0) := by
    intro x
    rcases he1 x with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hd1 : ((Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = 1)).card : ℝ) -
      ((Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = -1)).card : ℝ) = 2 * p229_W g I := by
    rw [← hsum, Finset.sum_congr rfl (fun x _ => hc1 x), Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.sum_boole]
  have hd2 : ((Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = 1)).card : ℝ) +
      ((Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = -1)).card : ℝ) = (2 : ℝ) ^ n := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib,
      ← Finset.sum_congr rfl (fun x _ => hc2 x), Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hd3 : (Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = 1)).card +
      (Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = -1)).card = 2 ^ n := by
    exact_mod_cast hd2
  have hd4 : (Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = 1)).card ≠
      (Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = -1)).card := by
    intro h
    rw [h, sub_self] at hd1
    exact hW (by linarith)
  rcases Nat.lt_or_gt_of_ne hd4 with h | h
  · refine hfin (Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = -1)) ?_ (by omega)
    intro y hy z hz
    rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2]
  · refine hfin (Finset.univ.filter (fun x : Fin n → Bool =>
        (if g x then (1 : ℝ) else -1) * p229_chi I x = 1)) ?_ (by omega)
    intro y hy z hz
    rw [(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2]

-- ===== MODULE M6 the statement's definitions (cube, jumps, sensitivity, fits) and the assembly
-- uses: M1 (flips), M4 (p229_interp), M5 (p229_GL). interface: p229_pt_mem_cube, p229_cube_surj, p229_jump_mem,
--   p229_jumps_finite, p229_sens_bdd, p229_sens_lower, p229_cnt_le, p229_fits, p229_deg_F, p229_deg_G, disproof

theorem p229_pt_mem_cube {n : ℕ} (m : ℝ) (x : Fin n → Bool) : p229_pt m x ∈ cube n m := by
  show ∀ i, p229_sg (x i) * m = -m ∨ p229_sg (x i) * m = m
  intro i
  cases x i
  · left
    rw [p229_sg_false, neg_one_mul]
  · right
    rw [p229_sg_true, one_mul]

theorem p229_cube_surj {n : ℕ} (m : ℝ) (p : Fin n → ℝ) (hp : p ∈ cube n m) :
    ∃ x : Fin n → Bool, p229_pt m x = p := by
  classical
  refine ⟨fun i => decide (p i = m), ?_⟩
  funext i
  show p229_sg (decide (p i = m)) * m = p i
  by_cases h : p i = m
  · rw [decide_eq_true h, p229_sg_true, one_mul, h]
  · rw [decide_eq_false h, p229_sg_false, neg_one_mul]
    rcases hp i with h1 | h1
    · exact h1.symm
    · exact absurd h1 h

theorem p229_jump_mem {n : ℕ} (m : ℝ) (x : Fin n → Bool) (i : Fin n) :
    p229_pt m (p229_flip x i) - p229_pt m x ∈ jumps m (p229_pt m x) := by
  have hi : (p229_pt m (p229_flip x i) - p229_pt m x) i = -(2 * m) ∨
      (p229_pt m (p229_flip x i) - p229_pt m x) i = 2 * m := by
    show p229_sg (p229_flip x i i) * m - p229_sg (x i) * m = -(2 * m) ∨
      p229_sg (p229_flip x i i) * m - p229_sg (x i) * m = 2 * m
    rw [p229_flip_apply_self x i, p229_sg_not]
    cases x i
    · right
      rw [p229_sg_false]
      ring
    · left
      rw [p229_sg_true]
      ring
  have hj : ∀ j, j ≠ i → (p229_pt m (p229_flip x i) - p229_pt m x) j = 0 := by
    intro j hji
    show p229_sg (p229_flip x i j) * m - p229_sg (x j) * m = 0
    rw [p229_flip_apply_ne x hji, sub_self]
  have hs : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i →
      (p229_pt m (p229_flip x i) - p229_pt m x) j ^ 2 = 0 := by
    intro j _ hji
    rw [hj j hji]
    norm_num
  show (∀ j, (p229_pt m (p229_flip x i) - p229_pt m x) j = -(2 * m) ∨
      (p229_pt m (p229_flip x i) - p229_pt m x) j = 0 ∨
      (p229_pt m (p229_flip x i) - p229_pt m x) j = 2 * m) ∧
    ∑ j, (p229_pt m (p229_flip x i) - p229_pt m x) j ^ 2 = (2 * m) ^ 2 ∧
    p229_pt m x + (p229_pt m (p229_flip x i) - p229_pt m x) ∈ cube n m
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · rw [h]
      rcases hi with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl (hj j h))
  · rw [Finset.sum_eq_single i hs (fun h => absurd (Finset.mem_univ i) h)]
    rcases hi with h1 | h1
    · rw [h1]
      ring
    · rw [h1]
  · rw [add_sub_cancel]
    exact p229_pt_mem_cube m _

theorem p229_jumps_finite {n : ℕ} (m : ℝ) (p : Fin n → ℝ) (T : Set (Fin n → ℝ)) :
    {q | q ∈ jumps m p ∧ p + q ∈ T}.Finite := by
  have hB : {q : Fin n → ℝ | ∀ i, q i ∈ ({-(2 * m), 0, 2 * m} : Set ℝ)}.Finite :=
    Set.Finite.pi' (fun _ => Set.toFinite _)
  refine hB.subset ?_
  rintro q ⟨hq, -⟩ i
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq.1 i

theorem p229_sens_bdd {n : ℕ} (m : ℝ) (S T : Set (Fin n → ℝ)) :
    BddAbove (Set.range (fun p : S =>
      {q | q ∈ jumps m (p : Fin n → ℝ) ∧ (p : Fin n → ℝ) + q ∈ T}.ncard)) := by
  have hB : {q : Fin n → ℝ | ∀ i, q i ∈ ({-(2 * m), 0, 2 * m} : Set ℝ)}.Finite :=
    Set.Finite.pi' (fun _ => Set.toFinite _)
  refine ⟨{q : Fin n → ℝ | ∀ i, q i ∈ ({-(2 * m), 0, 2 * m} : Set ℝ)}.ncard, ?_⟩
  rintro _ ⟨p, rfl⟩
  refine Set.ncard_le_ncard ?_ hB
  rintro q ⟨hq, -⟩ i
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq.1 i

theorem p229_sens_lower {n : ℕ} (m : ℝ) (hm : m ≠ 0) (S T : Set (Fin n → ℝ)) (x : Fin n → Bool)
    (hx : p229_pt m x ∈ S) (J : Finset (Fin n)) (hJ : ∀ i ∈ J, p229_pt m (p229_flip x i) ∈ T) :
    J.card ≤ sensitivity m S T := by
  classical
  have hinj : Set.InjOn (fun i => p229_pt m (p229_flip x i) - p229_pt m x) (J : Set (Fin n)) := by
    intro i _ j _ hij
    by_contra hne
    have h1 := congrFun hij i
    simp only [Pi.sub_apply, p229_pt] at h1
    rw [p229_flip_apply_self, p229_flip_apply_ne x hne, p229_sg_not, sub_self] at h1
    have h2 := p229_sg_mul_self (x i)
    have h3 : p229_sg (x i) * m = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, mul_zero] at h2
      exact zero_ne_one h2
    · exact hm h
  have hsub : (fun i => p229_pt m (p229_flip x i) - p229_pt m x) '' (J : Set (Fin n)) ⊆
      {q | q ∈ jumps m (p229_pt m x) ∧ p229_pt m x + q ∈ T} := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨p229_jump_mem m x i, ?_⟩
    rw [add_sub_cancel]
    exact hJ i hi
  unfold sensitivity
  refine le_ciSup_of_le (p229_sens_bdd m S T) ⟨p229_pt m x, hx⟩ ?_
  calc J.card = (J : Set (Fin n)).ncard := (Set.ncard_coe_finset J).symm
    _ = ((fun i => p229_pt m (p229_flip x i) - p229_pt m x) '' (J : Set (Fin n))).ncard :=
        (Set.InjOn.ncard_image hinj).symm
    _ ≤ {q | q ∈ jumps m (p229_pt m x) ∧ p229_pt m x + q ∈ T}.ncard :=
        Set.ncard_le_ncard hsub (p229_jumps_finite m _ T)

theorem p229_cnt_le {n : ℕ} (m : ℝ) (hm : m ≠ 0) (S T : Set (Fin n → ℝ)) (hST : S ∪ T = cube n m)
    (g : (Fin n → Bool) → Bool) (hg : ∀ x, g x = true ↔ p229_pt m x ∈ T) (x : Fin n → Bool) :
    p229_cnt g x ≤ max (sensitivity m S T) (sensitivity m T S) := by
  have hcube : ∀ y : Fin n → Bool, p229_pt m y ∈ S ∨ p229_pt m y ∈ T := fun y => by
    have h := p229_pt_mem_cube m y
    rw [← hST] at h
    exact h
  unfold p229_cnt
  by_cases hx : g x = true
  · refine le_max_of_le_right (p229_sens_lower m hm T S x ((hg x).mp hx) _ ?_)
    intro i hi
    have h1 : g (p229_flip x i) ≠ g x := (Finset.mem_filter.mp hi).2
    rcases hcube (p229_flip x i) with h | h
    · exact h
    · exact absurd (((hg _).mpr h).trans hx.symm) h1
  · have hxS : p229_pt m x ∈ S := by
      rcases hcube x with h | h
      · exact h
      · exact absurd ((hg x).mpr h) hx
    refine le_max_of_le_left (p229_sens_lower m hm S T x hxS _ ?_)
    intro i hi
    have h1 : g (p229_flip x i) ≠ g x := (Finset.mem_filter.mp hi).2
    apply (hg _).mp
    by_contra h2
    exact h1 ((Bool.not_eq_true _).mp h2 |>.trans ((Bool.not_eq_true _).mp hx).symm)

theorem p229_fits {n : ℕ} (m a b : ℝ) (S T : Set (Fin n → ℝ)) (hdis : Disjoint S T) (hST : S ∪ T = cube n m)
    (g : (Fin n → Bool) → Bool) (hg : ∀ x, g x = true ↔ p229_pt m x ∈ T) (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ x : Fin n → Bool, MvPolynomial.eval (p229_pt m x) P = if g x then 1 else 0) :
    fits a b S T (MvPolynomial.C a + P) (MvPolynomial.C b + (1 - P)) := by
  have hF : ∀ p : Fin n → ℝ,
      MvPolynomial.eval p (MvPolynomial.C a + P) = a + MvPolynomial.eval p P := by
    intro p
    simp only [map_add, MvPolynomial.eval_C]
  have hG : ∀ p : Fin n → ℝ,
      MvPolynomial.eval p (MvPolynomial.C b + (1 - P)) = b + (1 - MvPolynomial.eval p P) := by
    intro p
    simp only [map_add, map_sub, map_one, MvPolynomial.eval_C]
  rw [fits]
  constructor
  · intro p hp
    have hc : p ∈ cube n m := by
      rw [← hST]
      exact Or.inl hp
    obtain ⟨x, rfl⟩ := p229_cube_surj m p hc
    have hgx : ¬ g x = true := fun h => Set.disjoint_left.mp hdis hp ((hg x).mp h)
    rw [hF, hG, hP x, if_neg hgx]
    constructor
    · exact add_zero a
    · intro h
      linarith
  · intro p hp
    have hc : p ∈ cube n m := by
      rw [← hST]
      exact Or.inr hp
    obtain ⟨x, rfl⟩ := p229_cube_surj m p hc
    have hgx : g x = true := (hg x).mpr hp
    rw [hF, hG, hP x, if_pos hgx]
    constructor
    · intro h
      linarith
    · ring

theorem p229_deg_F {n : ℕ} (a : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.C a + P).totalDegree ≤ P.totalDegree := by
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  exact max_le (Nat.zero_le _) le_rfl

theorem p229_deg_G {n : ℕ} (b : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.C b + (1 - P)).totalDegree ≤ P.totalDegree := by
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  refine max_le (Nat.zero_le _) ((MvPolynomial.totalDegree_sub _ _).trans ?_)
  rw [MvPolynomial.totalDegree_one]
  exact max_le (Nat.zero_le _) le_rfl

end Mo204541Corrected

open OMA.S_mo_204541 Mo204541Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204541.main) := by
  intro hmain
  apply hmain
  refine ⟨2, by norm_num, ?_⟩
  intro n m a b S T F G hm _ hdis hST _ hmin
  classical
  let g : (Fin n → Bool) → Bool := fun x => decide (p229_pt m x ∈ T)
  have hg : ∀ x, g x = true ↔ p229_pt m x ∈ T := fun x => decide_eq_true_iff
  have hD : ∀ I : Finset (Fin n), p229_W g I ≠ 0 →
      I.card ≤ (max (sensitivity m S T) (sensitivity m T S)) ^ 2 := by
    intro I hW
    obtain ⟨x, hx⟩ := p229_GL g I hW
    exact hx.trans (Nat.pow_le_pow_left (p229_cnt_le m hm S T hST g hg x) 2)
  obtain ⟨P, hPdeg, hPval⟩ := p229_interp m hm g _ hD
  obtain ⟨hF, hG⟩ := hmin _ _ (p229_fits m a b S T hdis hST g hg P hPval)
  have h3 : max F.totalDegree G.totalDegree ≤ (max (sensitivity m S T) (sensitivity m T S)) ^ 2 :=
    max_le (hF.trans ((p229_deg_F a P).trans hPdeg)) (hG.trans ((p229_deg_G b P).trans hPdeg))
  rw [← Nat.cast_max, ← Nat.cast_max, Real.rpow_two]
  exact_mod_cast h3
