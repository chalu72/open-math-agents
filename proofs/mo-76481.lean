import OMAStatements.S_mo_76481

import Mathlib

/-!
# Abelian groups of subspaces of F₂ⁿ compatible with the subspace metric have at most 2ⁿ elements (MathOverflow 76481)

Since the identity is the zero subspace, dim(A*B) = d_S(A,B), hence A*A = 1 for every A. To each A attach the real vector
U_A on the 2ⁿ points of F₂ⁿ equal to (√2)^(−dim A) on A and 0 elsewhere; then ⟨U_A, U_B⟩ = (√2)^(−dim(A*B)). If
Σ c(A) U_A = 0, the squared norm of the combination is invariant under translating c by a group element, so every
translate gives a zero combination; summing coordinates gives P c = 0 with P(A,B) = (√2)^(dim(A*B)). P comes from a
matrix over ℤ[√2] which the ring homomorphism ℤ[√2] → F₂, √2 ↦ 0, turns into the identity, so det P ≠ 0 and c = 0. The
U_A are linearly independent in a space of dimension 2ⁿ. Attainment: spans of subsets of the standard basis with the
group structure of (F₂ⁿ, +) carried over through supports.
-/

namespace Mo76481Corrected
open OMA.S_mo_76481

theorem p_real_inj : Function.Injective (Zsqrtd.toReal (d := 2) (by norm_num)) := by
  apply Zsqrtd.toReal_injective
  intro n h
  have h1 : n < 2 := by nlinarith
  have h2 : -2 < n := by nlinarith
  interval_cases n <;> omega

/-- The matrix with entries `√2 ^ d (a * b)` is nonsingular. -/
theorem p_det {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G] (d : G → ℕ)
    (hd : ∀ a, d a = 0 ↔ a = 1) (hsq : ∀ a : G, a * a = 1) :
    (Matrix.of fun a b : G => (Real.sqrt 2) ^ d (a * b)).det ≠ 0 := by
  let P : Matrix G G (Zsqrtd 2) := Matrix.of fun a b => Zsqrtd.sqrtd ^ d (a * b)
  let r : Zsqrtd 2 →+* ℝ := Zsqrtd.toReal (by norm_num)
  let q : Zsqrtd 2 →+* ZMod 2 := Zsqrtd.lift ⟨0, by decide⟩
  have hr : r Zsqrtd.sqrtd = Real.sqrt 2 := by
    simp [r, Zsqrtd.toReal]
  have hq : q Zsqrtd.sqrtd = 0 := by
    simp [q]
  have h1 : (Matrix.of fun a b : G => (Real.sqrt 2) ^ d (a * b)) = r.mapMatrix P := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, P, map_pow, hr]
  have h2 : q.mapMatrix P = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, P, map_pow, hq,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, (hd _).2 (hsq a), pow_zero]
    · rw [if_neg hab]
      apply zero_pow
      intro h
      apply hab
      have h3 := (hd _).1 h
      exact mul_right_cancel (h3.trans (hsq b).symm)
  have h3 : P.det ≠ 0 := by
    intro h
    have h4 := RingHom.map_det q P
    rw [h2, h, map_zero, Matrix.det_one] at h4
    exact zero_ne_one h4
  rw [h1, ← RingHom.map_det]
  intro h
  exact h3 (p_real_inj (h.trans (map_zero r).symm))

/-- The abstract form of the upper bound. -/
theorem p_core {G V : Type*} [Fintype G] [DecidableEq G] [CommGroup G] [Fintype V] (d : G → ℕ)
    (hd : ∀ a, d a = 0 ↔ a = 1) (hsq : ∀ a : G, a * a = 1) (g : G → ℝ) (U : G → V → ℝ)
    (hU : ∀ a b, ∑ v, U a v * U b v = g (a * b))
    (hs : ∀ a, ∑ v, U a v = (Real.sqrt 2) ^ d a) :
    Fintype.card G ≤ Fintype.card V := by
  have hli : LinearIndependent ℝ U := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm : ∀ e : G → ℝ, ∑ v, (∑ a, e a * U a v) ^ 2
        = ∑ a, ∑ b, e a * e b * g (a * b) := by
      intro e
      simp only [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hU, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hc' : ∀ v, ∑ a, c a * U a v = 0 := by
      intro v
      have := congrFun hc v
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hz : ∑ a, ∑ b, c a * c b * g (a * b) = 0 := by
      rw [← hnorm]
      exact Finset.sum_eq_zero fun v _ => by rw [hc' v]; norm_num
    have hshift : ∀ x v, ∑ a, c (a * x) * U a v = 0 := by
      intro x
      have h0 : ∑ v, (∑ a, c (a * x) * U a v) ^ 2 = 0 := by
        rw [hnorm (fun a => c (a * x)), ← hz]
        refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun a => ?_
        refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun b => ?_
        have : a * x * (b * x) = a * b := by
          rw [mul_mul_mul_comm, hsq x, mul_one]
        simp only [Equiv.coe_mulRight, this]
      intro v
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)).1 h0 v
        (Finset.mem_univ v)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    have hP : (Matrix.of fun a b : G => (Real.sqrt 2) ^ d (a * b)).mulVec c = 0 := by
      funext x
      have h0 : ∑ v, ∑ a, c (a * x) * U a v = 0 :=
        Finset.sum_eq_zero fun v _ => hshift x v
      rw [Finset.sum_comm] at h0
      simp only [← Finset.mul_sum, hs] at h0
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h0]
      symm
      refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun a => ?_
      have : x * (a * x) = a := by
        rw [mul_left_comm, hsq x, mul_one]
      simp only [Equiv.coe_mulRight, this]
      ring
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (p_det d hd hsq) hP)
  have := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card] at this

theorem p_dS_bot {n : ℕ} (A : Sub n) : dS A ⊥ = Module.finrank (ZMod 2) A := by
  unfold dS
  rw [sup_bot_eq, inf_bot_eq, finrank_bot, Nat.sub_zero]

theorem p_dS_add {n : ℕ} (A B : Sub n) :
    dS A B + 2 * Module.finrank (ZMod 2) ↥(A ⊓ B)
      = Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 : Module.finrank (ZMod 2) ↥(A ⊓ B) ≤ Module.finrank (ZMod 2) ↥(A ⊔ B) :=
    Submodule.finrank_mono (inf_le_left.trans le_sup_left)
  unfold dS
  omega

open Classical in
theorem p_card {n : ℕ} (A : Sub n) :
    ∑ v : Fin n → ZMod 2, (if v ∈ A then (1 : ℝ) else 0) = 2 ^ Module.finrank (ZMod 2) A := by
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := A)
  rw [ZMod.card] at h
  have h' : Fintype.card {v // v ∈ A} = 2 ^ Module.finrank (ZMod 2) A :=
    (Fintype.card_congr (Equiv.refl _)).trans h
  rw [h', Nat.cast_pow, Nat.cast_ofNat]

theorem p_upper {n : ℕ} (G : Set (Sub n)) (inst : CommGroup G) (h : Compatible G inst) :
    Nat.card G ≤ 2 ^ n := by
  classical
  obtain ⟨h1, h2⟩ := h
  have : Finite (Sub n) := Finite.of_injective (fun A : Sub n => (A : Set (Fin n → ZMod 2)))
    SetLike.coe_injective
  have : Fintype G := Fintype.ofFinite G
  let d : G → ℕ := fun A => Module.finrank (ZMod 2) (A : Sub n)
  have hmul : ∀ A B : G, d (A * B) = dS (A : Sub n) (B : Sub n) := by
    intro A B
    rw [← h2 A B, h1, p_dS_bot]
  have hd : ∀ A : G, d A = 0 ↔ A = 1 := by
    intro A
    constructor
    · intro hA
      apply Subtype.ext
      rw [h1]
      exact Submodule.finrank_eq_zero.1 hA
    · intro hA
      show Module.finrank (ZMod 2) (A : Sub n) = 0
      rw [hA, h1, finrank_bot]
  have hsq : ∀ A : G, A * A = 1 := by
    intro A
    rw [← hd, hmul]
    unfold dS
    rw [sup_idem, inf_idem, Nat.sub_self]
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key := p_core (V := Fin n → ZMod 2) d hd hsq (fun A => ((Real.sqrt 2)⁻¹) ^ d A)
    (fun A v => ((Real.sqrt 2)⁻¹) ^ d A * (if v ∈ (A : Sub n) then (1 : ℝ) else 0)) ?_ ?_
  · rw [Nat.card_eq_fintype_card]
    refine key.trans (le_of_eq ?_)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · intro A B
    have e1 : ∀ v : Fin n → ZMod 2,
        ((Real.sqrt 2)⁻¹) ^ d A * (if v ∈ (A : Sub n) then (1 : ℝ) else 0)
          * (((Real.sqrt 2)⁻¹) ^ d B * (if v ∈ (B : Sub n) then (1 : ℝ) else 0))
        = ((Real.sqrt 2)⁻¹) ^ (d A + d B)
          * (if v ∈ ((A : Sub n) ⊓ (B : Sub n)) then (1 : ℝ) else 0) := by
      intro v
      rw [pow_add]
      by_cases hA : v ∈ (A : Sub n) <;> by_cases hB : v ∈ (B : Sub n) <;>
        simp [Submodule.mem_inf, hA, hB]
    have e2 := p_dS_add (A : Sub n) (B : Sub n)
    simp only [e1]
    rw [← Finset.mul_sum, p_card, hmul]
    have e3 : d A + d B = dS (A : Sub n) (B : Sub n)
        + 2 * Module.finrank (ZMod 2) ↥((A : Sub n) ⊓ (B : Sub n)) := e2.symm
    rw [e3, pow_add, pow_mul, inv_pow (Real.sqrt 2) 2, hs2, mul_assoc, ← mul_pow]
    norm_num
  · intro A
    rw [← Finset.mul_sum, p_card]
    show ((Real.sqrt 2)⁻¹) ^ d A * 2 ^ d A = _
    rw [← mul_pow]
    congr 1
    field_simp
    exact hs2.symm

/-- The coordinate subspace of the support of `f`. -/
noncomputable def pA {n : ℕ} (f : Fin n → ZMod 2) : Sub n :=
  Submodule.span (ZMod 2) ((Pi.basisFun (ZMod 2) (Fin n)) '' {i | f i ≠ 0})

theorem p_span_card {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) ((Pi.basisFun (ZMod 2) (Fin n)) '' (S : Set (Fin n)))) = S.card := by
  classical
  have hb := (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent
  rw [← Finset.coe_image, finrank_span_finset_eq_card]
  · exact Finset.card_image_of_injective _ hb.injective
  · rw [Finset.coe_image]
    exact (hb.linearIndepOn (S : Set (Fin n))).id_image

theorem p_dim {n : ℕ} (f : Fin n → ZMod 2) :
    Module.finrank (ZMod 2) (pA f) = ∑ i, (if f i ≠ 0 then 1 else 0) := by
  have hS : ((Finset.univ.filter fun i => f i ≠ 0 : Finset (Fin n)) : Set (Fin n))
      = {i | f i ≠ 0} := by
    ext i
    simp
  rw [Finset.sum_boole, Nat.cast_id, ← p_span_card, hS]
  rfl

theorem p_dim_sup {n : ℕ} (f g : Fin n → ZMod 2) :
    Module.finrank (ZMod 2) ↥(pA f ⊔ pA g) = ∑ i, (if f i ≠ 0 ∨ g i ≠ 0 then 1 else 0) := by
  have hS : ((Finset.univ.filter fun i => f i ≠ 0 ∨ g i ≠ 0 : Finset (Fin n)) : Set (Fin n))
      = {i | f i ≠ 0} ∪ {i | g i ≠ 0} := by
    ext i
    simp
  rw [Finset.sum_boole, Nat.cast_id, ← p_span_card, hS]
  unfold pA
  rw [← Submodule.span_union, ← Set.image_union]

theorem p_dS_pA {n : ℕ} (f g : Fin n → ZMod 2) :
    dS (pA f) (pA g) = Module.finrank (ZMod 2) (pA (f + g)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (pA f) (pA g)
  have h2 := p_dS_add (pA f) (pA g)
  have h3 : Module.finrank (ZMod 2) (pA (f + g)) + (Module.finrank (ZMod 2) (pA f)
      + Module.finrank (ZMod 2) (pA g)) = 2 * Module.finrank (ZMod 2) ↥(pA f ⊔ pA g) := by
    rw [p_dim, p_dim, p_dim, p_dim_sup, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    generalize f i = x
    generalize g i = y
    revert x y
    decide
  omega

theorem p_zero {n : ℕ} : pA (0 : Fin n → ZMod 2) = ⊥ := by
  unfold pA
  simp

theorem p_inj {n : ℕ} : Function.Injective (pA (n := n)) := by
  intro f g h
  have h1 := p_dS_pA f g
  rw [h] at h1
  unfold dS at h1
  rw [sup_idem, inf_idem, Nat.sub_self, p_dim] at h1
  have h2 := Finset.sum_eq_zero_iff.1 h1.symm
  funext i
  have h3 := h2 i (Finset.mem_univ i)
  rw [Pi.add_apply] at h3
  revert h3
  generalize f i = x
  generalize g i = y
  revert x y
  decide

theorem p_exists (n : ℕ) :
    ∃ (G : Set (Sub n)) (inst : CommGroup G), Compatible G inst ∧ Nat.card G = 2 ^ n := by
  let e : Multiplicative (Fin n → ZMod 2) ≃ Set.range (pA (n := n)) :=
    Multiplicative.toAdd.trans (Equiv.ofInjective _ p_inj)
  refine ⟨Set.range (pA (n := n)), e.symm.commGroup, ⟨?_, ?_⟩, ?_⟩
  · show pA (0 : Fin n → ZMod 2) = ⊥
    exact p_zero
  · intro A B
    obtain ⟨f, rfl⟩ := e.surjective A
    obtain ⟨g, rfl⟩ := e.surjective B
    show dS (pA (Multiplicative.toAdd (e.symm (e f) * e.symm (e g)))) (pA 0)
      = dS (pA (Multiplicative.toAdd f)) (pA (Multiplicative.toAdd g))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, p_zero, p_dS_bot, p_dS_pA, toAdd_mul]
  · rw [← Nat.card_congr e, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]

end Mo76481Corrected

open OMA.S_mo_76481 Mo76481Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_76481.main := by
  intro n
  exact ⟨fun G inst h => p_upper G inst h, p_exists n⟩
