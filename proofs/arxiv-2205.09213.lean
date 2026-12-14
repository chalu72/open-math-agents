import OMAStatements.S_arxiv_2205_09213

import Mathlib

/-!
# arXiv 2205.09213: the convex splitting B = B⁺ - B⁻ with B⁻ positive semidefinite

λ·1 - B is Hermitian with eigenvalues λ - μ ≥ 0, the all-ones matrix is Aᴴ A for the 1 × N matrix of ones, and β ≥ 0;
the entries follow from the choice of β and from the diagonal of the positive semidefinite matrix λ·1 - B.
-/

namespace Arxiv220509213Corrected
open OMA.S_arxiv_2205_09213

-- lam * 1 - B is positive semidefinite: its eigenvalues lie in its spectrum {lam} - spectrum B,
-- and every mu in spectrum B has |mu| <= lam.
open scoped Pointwise in
theorem p74_lamB (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (hB : B.IsSymm)
    (hlam : IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) lam) (hl : 0 < lam) :
    (lam • (1 : Matrix (Fin N) (Fin N) ℝ) - B).PosSemidef := by
  have hH : B.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB
  have hAH : (lam • (1 : Matrix (Fin N) (Fin N) ℝ) - B).IsHermitian :=
    (Matrix.PosSemidef.one.smul hl.le).1.sub hH
  have hs : spectrum ℝ (lam • (1 : Matrix (Fin N) (Fin N) ℝ) - B) = ({lam} : Set ℝ) - spectrum ℝ B := by
    rw [spectrum.singleton_sub_eq, Algebra.algebraMap_eq_smul_one]
  rw [hAH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  show (0 : ℝ) ≤ hAH.eigenvalues i
  have hm := hAH.eigenvalues_mem_spectrum_real i
  have hm2 : hAH.eigenvalues i ∈ ({lam} : Set ℝ) - spectrum ℝ B := by
    rw [← hs]
    exact hm
  obtain ⟨l, hl1, μ, hμ, he⟩ := Set.mem_sub.mp hm2
  rw [Set.mem_singleton_iff] at hl1
  have h1 : |μ| ≤ lam := hlam.2 ⟨μ, hμ, rfl⟩
  have h2 := le_abs_self μ
  rw [← he, hl1]
  linarith

theorem p74_ones (N : ℕ) : (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin N) (Fin N) ℝ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self
    (Matrix.of (fun (_ : Fin 1) (_ : Fin N) => (1 : ℝ)))
  convert h using 1
  ext i j
  simp [Matrix.mul_apply]

end Arxiv220509213Corrected

open OMA.S_arxiv_2205_09213 Arxiv220509213Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_09213.main := by
  intro N B lam beta hB hlam hl hbeta
  have hb0 : 0 ≤ beta := hbeta.2 (Set.mem_insert 0 _)
  have hA := p74_lamB N B lam hB hlam hl
  have hO := p74_ones N
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Bplus
    exact (Matrix.PosDef.one.smul hl).add_posSemidef (hO.smul hb0)
  · have e : Bplus N lam beta - B =
        (lam • (1 : Matrix (Fin N) (Fin N) ℝ) - B) + beta • Matrix.of (fun _ _ => (1 : ℝ)) := by
      unfold Bplus
      abel
    rw [e]
    exact hA.add (hO.smul hb0)
  · intro i j
    by_cases h : i = j
    · subst h
      simp [Bplus]
      linarith
    · simp [Bplus, Matrix.one_apply_ne h]
      exact hb0
  · intro i j
    by_cases h : i = j
    · subst h
      have hd := hA.diag_nonneg (i := i)
      simp [Bplus] at hd ⊢
      linarith
    · have hle : B i j ≤ beta := hbeta.2 (Set.mem_insert_of_mem _ ⟨i, j, h, rfl⟩)
      simp [Bplus, Matrix.one_apply_ne h]
      linarith
