import OMAStatements.S_mo_282974

import Mathlib

/-!
# The second cohomology of the semigroup of nonzero Hilbert polynomials with values in ZMod 2 is not zero

Every element of G is a nonzero polynomial. For nonzero polynomials the degree and the 2-adic valuation of the
leading coefficient are additive on products, so
c(x, y) = (degree of x mod 2) * (2-adic valuation of the leading coefficient of y mod 2) is additive in each
argument and therefore satisfies the cocycle identity. A coboundary b x + b y - b (x * y) is symmetric, because
G is commutative. But x = X + 1 and y = (X + 1)(X + 2)/2, the Hilbert polynomials of the projective line and the
projective plane (ideal ⊥ in 2 and 3 variables; the number of monomials of degree n is n + 1 and
(n + 1)(n + 2)/2), give c(x, y) = 1 and c(y, x) = 0.
-/

namespace Mo282974Corrected
open OMA.S_mo_282974

/-- The number of monomials of degree `n` in `k` variables. -/
theorem p415_finrank (k n : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin k) ℚ n) = (k + n - 1).choose n := by
  have hs : {d : Fin k →₀ ℕ | Finsupp.degree d = n} =
      ((Finset.univ : Finset (Fin k)).finsuppAntidiag n : Set (Fin k →₀ ℕ)) := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_finsuppAntidiag, Finset.subset_univ,
      and_true, Finsupp.degree_eq_sum]
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported, hs,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]

theorem p415_inj (k : ℕ) : Function.Injective
    ⇑(Ideal.Quotient.mkₐ ℚ (⊥ : Ideal (MvPolynomial (Fin k) ℚ))).toLinearMap := by
  intro a b h
  have h' : Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin k) ℚ)) a =
      Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin k) ℚ)) b := h
  rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h'
  exact h'

theorem p415_hilb_finrank (N n : ℕ) :
    Module.finrank ℚ ((MvPolynomial.homogeneousSubmodule (Fin (N+1)) ℚ n).map
      (Ideal.Quotient.mkₐ ℚ (⊥ : Ideal (OMA.S_mo_282974.R N))).toLinearMap) =
      (N + 1 + n - 1).choose n := by
  rw [← (Submodule.equivMapOfInjective _ (p415_inj (N + 1)) _).finrank_eq, p415_finrank]

theorem p415_bot_hom (N : ℕ) : ∀ f ∈ (⊥ : Ideal (OMA.S_mo_282974.R N)), ∀ n,
    MvPolynomial.homogeneousComponent n f ∈ (⊥ : Ideal (OMA.S_mo_282974.R N)) := by
  intro f hf n
  rw [Ideal.mem_bot] at hf
  rw [hf, map_zero]
  exact Ideal.zero_mem _

/-- The Hilbert polynomial of the projective line. -/
noncomputable def p415_x : Polynomial ℚ := Polynomial.X + Polynomial.C 1

/-- The Hilbert polynomial of the projective plane. -/
noncomputable def p415_y : Polynomial ℚ :=
  Polynomial.C ((2 : ℕ) : ℚ)⁻¹ * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2))

theorem p415_hilbert_x : OMA.S_mo_282974.Hilbert p415_x := by
  refine ⟨1, ⊥, p415_bot_hom 1, 0, ?_⟩
  intro n _
  rw [p415_hilb_finrank, show 1 + 1 + n - 1 = n + 1 by omega, Nat.choose_succ_self_right]
  unfold p415_x
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add,
    Nat.cast_one]

theorem p415_hilbert_y : OMA.S_mo_282974.Hilbert p415_y := by
  refine ⟨2, ⊥, p415_bot_hom 2, 0, ?_⟩
  intro n _
  rw [p415_hilb_finrank, show 2 + 1 + n - 1 = n + 2 by omega, Nat.choose_symm_add,
    Nat.cast_choose_two]
  unfold p415_y
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Nat.cast_add, Nat.cast_ofNat]
  ring

theorem p415_x_ne : p415_x ≠ 0 := Polynomial.X_add_C_ne_zero 1

theorem p415_y_ne : p415_y ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (by norm_num)))
    (mul_ne_zero (Polynomial.X_add_C_ne_zero 1) (Polynomial.X_add_C_ne_zero 2))

theorem p415_mem_x : p415_x ∈ OMA.S_mo_282974.G :=
  Subsemigroup.subset_closure ⟨p415_x_ne, p415_hilbert_x⟩

theorem p415_mem_y : p415_y ∈ OMA.S_mo_282974.G :=
  Subsemigroup.subset_closure ⟨p415_y_ne, p415_hilbert_y⟩

theorem p415_ne (x : Polynomial ℚ) (hx : x ∈ OMA.S_mo_282974.G) : x ≠ 0 := by
  refine Subsemigroup.closure_induction (p := fun x _ => x ≠ 0) ?_ ?_ hx
  · intro x h
    exact h.1
  · intro x y _ _ hx hy
    exact mul_ne_zero hx hy

/-- The cocycle: (degree mod 2) times (2-adic valuation of the leading coefficient mod 2). -/
noncomputable def p415_c (x y : Polynomial ℚ) : ZMod 2 :=
  (x.natDegree : ZMod 2) * ((padicValRat 2 y.leadingCoeff : ℤ) : ZMod 2)

theorem p415_c_mul_left (x y z : Polynomial ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    p415_c (x * y) z = p415_c x z + p415_c y z := by
  unfold p415_c
  rw [Polynomial.natDegree_mul hx hy, Nat.cast_add]
  ring

theorem p415_c_mul_right (x y z : Polynomial ℚ) (hy : y ≠ 0) (hz : z ≠ 0) :
    p415_c x (y * z) = p415_c x y + p415_c x z := by
  unfold p415_c
  rw [Polynomial.leadingCoeff_mul,
    padicValRat.mul (Polynomial.leadingCoeff_ne_zero.mpr hy) (Polynomial.leadingCoeff_ne_zero.mpr hz),
    Int.cast_add]
  ring

theorem p415_c_xy : p415_c p415_x p415_y = 1 := by
  unfold p415_c p415_x p415_y
  rw [Polynomial.natDegree_X_add_C, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C, Polynomial.leadingCoeff_X_add_C,
    mul_one, mul_one, padicValRat.inv, padicValRat.self (by norm_num)]
  decide

theorem p415_c_yx : p415_c p415_y p415_x = 0 := by
  unfold p415_c p415_x
  rw [Polynomial.leadingCoeff_X_add_C, padicValRat.one, Int.cast_zero, mul_zero]

end Mo282974Corrected

open OMA.S_mo_282974 Mo282974Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282974.main) := by
  intro h
  obtain ⟨b, hb⟩ := h (fun x y => p415_c x.1 y.1) (by
    intro x y z
    show p415_c x.1 y.1 + p415_c (x.1 * y.1) z.1 = p415_c y.1 z.1 + p415_c x.1 (y.1 * z.1)
    rw [p415_c_mul_left _ _ _ (p415_ne _ x.2) (p415_ne _ y.2),
      p415_c_mul_right _ _ _ (p415_ne _ y.2) (p415_ne _ z.2)]
    ring)
  have h1 : p415_c p415_x p415_y = b ⟨p415_x, p415_mem_x⟩ + b ⟨p415_y, p415_mem_y⟩ -
      b (⟨p415_x, p415_mem_x⟩ * ⟨p415_y, p415_mem_y⟩) := hb ⟨p415_x, p415_mem_x⟩ ⟨p415_y, p415_mem_y⟩
  have h2 : p415_c p415_y p415_x = b ⟨p415_y, p415_mem_y⟩ + b ⟨p415_x, p415_mem_x⟩ -
      b (⟨p415_y, p415_mem_y⟩ * ⟨p415_x, p415_mem_x⟩) := hb ⟨p415_y, p415_mem_y⟩ ⟨p415_x, p415_mem_x⟩
  have hc : (⟨p415_x, p415_mem_x⟩ : G) * ⟨p415_y, p415_mem_y⟩ =
      ⟨p415_y, p415_mem_y⟩ * ⟨p415_x, p415_mem_x⟩ := Subtype.ext (mul_comm p415_x p415_y)
  rw [hc, p415_c_xy] at h1
  rw [p415_c_yx] at h2
  have h3 : (1 : ZMod 2) = 0 := by
    rw [h1, h2]
    ring
  exact absurd h3 (by decide)
