import OMAStatements.S_arxiv_2108_04120

import Mathlib

/-!
# arXiv:2108.04120, Lemma 5.1 with the branch constraint on L: still false for `Pos` as in Definition 2.5

d = 2 and ρ = 1 ⊕ χ, where χ is the sign character of SL₂(ℤ) through SL₂(ℤ/2) ≅ S₃: for g = [[a, b], [c, d]],
χ(g) = (−1)^(ab + bc + cd) with the entries read mod 2 (`p319_sgn`; multiplicative by a finite check, `p319_key`,
`p319_sgn_mul`). χ(T) = −1 and χ(−I) = 1 (`p319_sgn_T`, `p319_sgn_neg_one`), so ρ(T) = diag(1, −1) and ρ(−I) = 1.
L = diag(0, 1/2) is real, Hermitian and diagonal, e(L) = diag(1, −1) = ρ(T) (`p319_e_L`, `p319_rho_T_eq`), and its
diagonal entries differ by 1/2, which is not an integer, so the new hypothesis holds (`p319_branch`).
h = [[2, 1], [1, 2]] is positive definite and ρ(−I) = 1, so h ∈ Pos ρ (`p319_h_mem`). At z = 1 the (0, 1) entry of
e(−L) h e(L) is −1, not 1 (`p319_final`).
The reason: `Pos ρ` does not make h invariant under ρ(T).
-/

namespace Arxiv210804120Corrected
open OMA.S_arxiv_2108_04120

/-! ### The sign character of `SL₂(ℤ)` through `SL₂(ℤ/2)`

For `g = [[a, b], [c, d]]` put `χ(g) = (-1)^(ab + bc + cd)` with the entries read mod 2. -/

/-- `x ↦ (-1)^x` on `ℤ/2`, with values in `ℤ`. -/
def p319_eps (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

/-- Multiplicativity of the sign on matrices of determinant 1 over `ℤ/2` (a finite check). -/
theorem p319_key : ∀ a b c d a' b' c' d' : ZMod 2, a * d - b * c = 1 → a' * d' - b' * c' = 1 →
    p319_eps ((a * a' + b * c') * (a * b' + b * d') + (a * b' + b * d') * (c * a' + d * c') +
        (c * a' + d * c') * (c * b' + d * d')) =
      p319_eps (a * b + b * c + c * d) * p319_eps (a' * b' + b' * c' + c' * d') := by
  decide

/-- The sign character as a function `SL₂(ℤ) → ℤ`. -/
def p319_sgn (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  p319_eps (((g.1 0 0 : ℤ) : ZMod 2) * ((g.1 0 1 : ℤ) : ZMod 2) +
    ((g.1 0 1 : ℤ) : ZMod 2) * ((g.1 1 0 : ℤ) : ZMod 2) +
    ((g.1 1 0 : ℤ) : ZMod 2) * ((g.1 1 1 : ℤ) : ZMod 2))

theorem p319_det (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((g.1 0 0 : ℤ) : ZMod 2) * ((g.1 1 1 : ℤ) : ZMod 2) -
      ((g.1 0 1 : ℤ) : ZMod 2) * ((g.1 1 0 : ℤ) : ZMod 2) = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using h2

theorem p319_entry (g k : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (((g * k).1 i j : ℤ) : ZMod 2) =
      ((g.1 i 0 : ℤ) : ZMod 2) * ((k.1 0 j : ℤ) : ZMod 2) +
        ((g.1 i 1 : ℤ) : ZMod 2) * ((k.1 1 j : ℤ) : ZMod 2) := by
  have h : (g * k).1 i j = g.1 i 0 * k.1 0 j + g.1 i 1 * k.1 1 j := by
    show (g.1 * k.1) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, Int.cast_add, Int.cast_mul, Int.cast_mul]

theorem p319_sgn_mul (g k : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    p319_sgn (g * k) = p319_sgn g * p319_sgn k := by
  have h := p319_key _ _ _ _ _ _ _ _ (p319_det g) (p319_det k)
  unfold p319_sgn
  rw [p319_entry g k 0 0, p319_entry g k 0 1, p319_entry g k 1 0, p319_entry g k 1 1]
  exact h

theorem p319_sgn_one : p319_sgn 1 = 1 := by
  decide

theorem p319_sgn_T : p319_sgn OMA.S_arxiv_2108_04120.T = -1 := by
  decide

theorem p319_sgn_neg_one : p319_sgn (-1) = 1 := by
  decide

/-! ### The representation `ρ = 1 ⊕ χ` -/

theorem p319_diag_one : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem p319_diag_mul (a b : ℂ) :
    Matrix.diagonal ![1, a * b] = Matrix.diagonal ![1, a] * Matrix.diagonal ![1, b] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · exact (one_mul (1 : ℂ)).symm
  · rfl

/-- `g ↦ diag(1, χ(g))` as a monoid homomorphism into the matrices. -/
noncomputable def p319_F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := Matrix.diagonal ![1, ((p319_sgn g : ℤ) : ℂ)]
  map_one' := by
    rw [p319_sgn_one, Int.cast_one]
    exact p319_diag_one
  map_mul' g k := by
    rw [p319_sgn_mul, Int.cast_mul]
    exact p319_diag_mul _ _

/-- The representation `ρ = 1 ⊕ χ` of `SL₂(ℤ)` on `ℂ²`. -/
noncomputable def p319_rho :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  MonoidHom.toHomUnits p319_F

theorem p319_rho_coe (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((p319_rho g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, ((p319_sgn g : ℤ) : ℂ)] :=
  rfl

theorem p319_rho_T :
    ((p319_rho OMA.S_arxiv_2108_04120.T : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, -1] := by
  rw [p319_rho_coe, p319_sgn_T, Int.cast_neg, Int.cast_one]

theorem p319_rho_neg_one :
    ((p319_rho (-1) : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [p319_rho_coe, p319_sgn_neg_one, Int.cast_one]
  exact p319_diag_one

/-! ### The exponent matrix `L = diag(0, 1/2)` -/

/-- `e` of a diagonal matrix is the diagonal matrix of the scalar exponentials. -/
theorem p319_e_diagonal {d : ℕ} (v : Fin d → ℂ) :
    OMA.S_arxiv_2108_04120.e (Matrix.diagonal v) =
      Matrix.diagonal (fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v i)) := by
  unfold OMA.S_arxiv_2108_04120.e
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

noncomputable def p319_L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1 / 2]

theorem p319_L00 : p319_L 0 0 = 0 := by
  unfold p319_L
  rw [Matrix.diagonal_apply_eq]
  rfl

theorem p319_L11 : p319_L 1 1 = 1 / 2 := by
  unfold p319_L
  rw [Matrix.diagonal_apply_eq]
  rfl

theorem p319_herm : p319_L.IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  show star ![(0 : ℂ), 1 / 2] = ![0, 1 / 2]
  funext i
  fin_cases i
  · exact star_zero ℂ
  · show star ((1 : ℂ) / 2) = 1 / 2
    rw [star_div₀, star_one, star_ofNat]

theorem p319_im : ∀ i j, (p319_L i j).im = 0 := by
  intro i j
  unfold p319_L
  rw [Matrix.diagonal_apply]
  split_ifs with hij
  · fin_cases i
    · exact Complex.zero_im
    · show ((1 : ℂ) / 2).im = 0
      rw [Complex.div_ofNat_im, Complex.one_im, zero_div]
  · exact Complex.zero_im

theorem p319_isDiag : p319_L.IsDiag :=
  Matrix.isDiag_diagonal _

theorem p319_half_ne (n : ℤ) : (1 / 2 : ℂ) ≠ (n : ℂ) := by
  intro h
  have h2 : ((2 * n - 1 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (-2 : ℂ) * h
  have h3 : 2 * n - 1 = 0 := (Int.cast_eq_zero (α := ℂ)).1 h2
  omega

/-- The branch constraint: diagonal entries of `L` that differ by an integer are equal. -/
theorem p319_branch :
    ∀ i j, (∃ n : ℤ, p319_L i i - p319_L j j = (n : ℂ)) → p319_L i i = p319_L j j := by
  intro i j hn
  obtain ⟨n, hn⟩ := hn
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have hn' : p319_L 0 0 - p319_L 1 1 = (n : ℂ) := hn
    rw [p319_L00, p319_L11] at hn'
    refine p319_half_ne (-n) ?_
    push_cast
    linear_combination -hn'
  · exfalso
    have hn' : p319_L 1 1 - p319_L 0 0 = (n : ℂ) := hn
    rw [p319_L00, p319_L11] at hn'
    refine p319_half_ne n ?_
    linear_combination hn'
  · rfl

theorem p319_e_L : OMA.S_arxiv_2108_04120.e p319_L = Matrix.diagonal ![1, -1] := by
  unfold p319_L
  rw [p319_e_diagonal]
  congr 1
  funext i
  fin_cases i
  · show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 0) = 1
    rw [mul_zero, Complex.exp_zero]
  · show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_pi_mul_I

theorem p319_e_neg_L :
    OMA.S_arxiv_2108_04120.e (-((1 : ℂ) • p319_L)) = Matrix.diagonal ![1, -1] := by
  rw [one_smul]
  unfold p319_L
  rw [Matrix.diagonal_neg, p319_e_diagonal]
  congr 1
  funext i
  fin_cases i
  · show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-0)) = 1
    rw [neg_zero, mul_zero, Complex.exp_zero]
  · show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(1 / 2))) = -1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-(1 / 2)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

theorem p319_rho_T_isDiag :
    ((p319_rho OMA.S_arxiv_2108_04120.T : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
  rw [p319_rho_T]
  exact Matrix.isDiag_diagonal _

theorem p319_rho_T_eq :
    ((p319_rho OMA.S_arxiv_2108_04120.T : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = OMA.S_arxiv_2108_04120.e p319_L := by
  rw [p319_rho_T, p319_e_L]

/-! ### The matrix `h = [[2, 1], [1, 2]]` -/

noncomputable def p319_h : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]

open scoped ComplexOrder in
theorem p319_h_posDef : p319_h.PosDef := by
  have hB : p319_h = 1 + (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold p319_h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_one, star_zero, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        mul_one, mul_zero, add_zero, zero_add] <;> norm_num
  rw [hB]
  exact Matrix.PosDef.add_posSemidef Matrix.PosDef.one
    (Matrix.posSemidef_conjTranspose_mul_self _)

open scoped ComplexOrder in
theorem p319_h_mem : p319_h ∈ OMA.S_arxiv_2108_04120.Pos p319_rho := by
  refine And.intro p319_h_posDef ?_
  rw [p319_rho_neg_one, Matrix.transpose_one, Matrix.map_one _ (star_zero ℂ) (star_one ℂ),
    one_mul, mul_one]

/-- The conclusion of the lemma fails at `z = 1`: the `(0, 1)` entry changes sign. -/
theorem p319_final :
    OMA.S_arxiv_2108_04120.e (-((1 : ℂ) • p319_L)) * p319_h *
      OMA.S_arxiv_2108_04120.e ((1 : ℂ) • p319_L) ≠ p319_h := by
  intro H
  rw [p319_e_neg_L, one_smul, p319_e_L] at H
  have H01 : ![(1 : ℂ), -1] 0 * p319_h 0 1 * ![(1 : ℂ), -1] 1 = p319_h 0 1 := by
    have H' := congrFun (congrFun H 0) 1
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at H'
  have h01 : p319_h 0 1 = 1 := rfl
  have a0 : ![(1 : ℂ), -1] 0 = 1 := rfl
  have a1 : ![(1 : ℂ), -1] 1 = -1 := rfl
  rw [h01, a0, a1] at H01
  norm_num at H01

end Arxiv210804120Corrected

open OMA.S_arxiv_2108_04120 Arxiv210804120Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  intro H
  exact p319_final (H 2 p319_rho p319_L p319_herm p319_im p319_isDiag p319_branch
    p319_rho_T_isDiag p319_rho_T_eq p319_h p319_h_mem 1)
