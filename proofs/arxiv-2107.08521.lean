import OMAStatements.S_arxiv_2107_08521

import Mathlib

/-!
# arXiv 2107.08521: the determinant of the 5 × 5 matrix of Lemma lem:K_i-prod (4 times the printed formula)

Jmat j = (π / u²) • P(j²) with u = j⁴ + 1 and a matrix P with polynomial entries; det P is computed by the Leibniz
expansion and `ring`.
-/

namespace Arxiv210708521Corrected
open OMA.S_arxiv_2107_08521 Real

-- With u = j^4 + 1 and x = j^2: Jmat j = (pi / u^2) * P(x) for a matrix P with polynomial entries;
-- det P(x) = 4 x^4 (3 x^8 + 22 x^6 + 51 x^4 + 48 x^2 + 16) (x^2 + 1)^4 by the Leibniz expansion
-- (generic 5 x 5 determinant formula, then ring), and det (c * P) = c^5 det P.
theorem p74_det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 - A 0 0 * A 1 1 * A 2 3 * A 3 2
      - A 0 0 * A 1 2 * A 2 1 * A 3 3 + A 0 0 * A 1 2 * A 2 3 * A 3 1
      + A 0 0 * A 1 3 * A 2 1 * A 3 2 - A 0 0 * A 1 3 * A 2 2 * A 3 1
      - A 0 1 * A 1 0 * A 2 2 * A 3 3 + A 0 1 * A 1 0 * A 2 3 * A 3 2
      + A 0 1 * A 1 2 * A 2 0 * A 3 3 - A 0 1 * A 1 2 * A 2 3 * A 3 0
      - A 0 1 * A 1 3 * A 2 0 * A 3 2 + A 0 1 * A 1 3 * A 2 2 * A 3 0
      + A 0 2 * A 1 0 * A 2 1 * A 3 3 - A 0 2 * A 1 0 * A 2 3 * A 3 1
      - A 0 2 * A 1 1 * A 2 0 * A 3 3 + A 0 2 * A 1 1 * A 2 3 * A 3 0
      + A 0 2 * A 1 3 * A 2 0 * A 3 1 - A 0 2 * A 1 3 * A 2 1 * A 3 0
      - A 0 3 * A 1 0 * A 2 1 * A 3 2 + A 0 3 * A 1 0 * A 2 2 * A 3 1
      + A 0 3 * A 1 1 * A 2 0 * A 3 2 - A 0 3 * A 1 1 * A 2 2 * A 3 0
      - A 0 3 * A 1 2 * A 2 0 * A 3 1 + A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem p74_det5 (A : Matrix (Fin 5) (Fin 5) ℝ) : A.det =
      A 0 0 * A 1 1 * A 2 2 * A 3 3 * A 4 4 - A 0 0 * A 1 1 * A 2 2 * A 3 4 * A 4 3
      - A 0 0 * A 1 1 * A 2 3 * A 3 2 * A 4 4 + A 0 0 * A 1 1 * A 2 3 * A 3 4 * A 4 2
      + A 0 0 * A 1 1 * A 2 4 * A 3 2 * A 4 3 - A 0 0 * A 1 1 * A 2 4 * A 3 3 * A 4 2
      - A 0 0 * A 1 2 * A 2 1 * A 3 3 * A 4 4 + A 0 0 * A 1 2 * A 2 1 * A 3 4 * A 4 3
      + A 0 0 * A 1 2 * A 2 3 * A 3 1 * A 4 4 - A 0 0 * A 1 2 * A 2 3 * A 3 4 * A 4 1
      - A 0 0 * A 1 2 * A 2 4 * A 3 1 * A 4 3 + A 0 0 * A 1 2 * A 2 4 * A 3 3 * A 4 1
      + A 0 0 * A 1 3 * A 2 1 * A 3 2 * A 4 4 - A 0 0 * A 1 3 * A 2 1 * A 3 4 * A 4 2
      - A 0 0 * A 1 3 * A 2 2 * A 3 1 * A 4 4 + A 0 0 * A 1 3 * A 2 2 * A 3 4 * A 4 1
      + A 0 0 * A 1 3 * A 2 4 * A 3 1 * A 4 2 - A 0 0 * A 1 3 * A 2 4 * A 3 2 * A 4 1
      - A 0 0 * A 1 4 * A 2 1 * A 3 2 * A 4 3 + A 0 0 * A 1 4 * A 2 1 * A 3 3 * A 4 2
      + A 0 0 * A 1 4 * A 2 2 * A 3 1 * A 4 3 - A 0 0 * A 1 4 * A 2 2 * A 3 3 * A 4 1
      - A 0 0 * A 1 4 * A 2 3 * A 3 1 * A 4 2 + A 0 0 * A 1 4 * A 2 3 * A 3 2 * A 4 1
      - A 0 1 * A 1 0 * A 2 2 * A 3 3 * A 4 4 + A 0 1 * A 1 0 * A 2 2 * A 3 4 * A 4 3
      + A 0 1 * A 1 0 * A 2 3 * A 3 2 * A 4 4 - A 0 1 * A 1 0 * A 2 3 * A 3 4 * A 4 2
      - A 0 1 * A 1 0 * A 2 4 * A 3 2 * A 4 3 + A 0 1 * A 1 0 * A 2 4 * A 3 3 * A 4 2
      + A 0 1 * A 1 2 * A 2 0 * A 3 3 * A 4 4 - A 0 1 * A 1 2 * A 2 0 * A 3 4 * A 4 3
      - A 0 1 * A 1 2 * A 2 3 * A 3 0 * A 4 4 + A 0 1 * A 1 2 * A 2 3 * A 3 4 * A 4 0
      + A 0 1 * A 1 2 * A 2 4 * A 3 0 * A 4 3 - A 0 1 * A 1 2 * A 2 4 * A 3 3 * A 4 0
      - A 0 1 * A 1 3 * A 2 0 * A 3 2 * A 4 4 + A 0 1 * A 1 3 * A 2 0 * A 3 4 * A 4 2
      + A 0 1 * A 1 3 * A 2 2 * A 3 0 * A 4 4 - A 0 1 * A 1 3 * A 2 2 * A 3 4 * A 4 0
      - A 0 1 * A 1 3 * A 2 4 * A 3 0 * A 4 2 + A 0 1 * A 1 3 * A 2 4 * A 3 2 * A 4 0
      + A 0 1 * A 1 4 * A 2 0 * A 3 2 * A 4 3 - A 0 1 * A 1 4 * A 2 0 * A 3 3 * A 4 2
      - A 0 1 * A 1 4 * A 2 2 * A 3 0 * A 4 3 + A 0 1 * A 1 4 * A 2 2 * A 3 3 * A 4 0
      + A 0 1 * A 1 4 * A 2 3 * A 3 0 * A 4 2 - A 0 1 * A 1 4 * A 2 3 * A 3 2 * A 4 0
      + A 0 2 * A 1 0 * A 2 1 * A 3 3 * A 4 4 - A 0 2 * A 1 0 * A 2 1 * A 3 4 * A 4 3
      - A 0 2 * A 1 0 * A 2 3 * A 3 1 * A 4 4 + A 0 2 * A 1 0 * A 2 3 * A 3 4 * A 4 1
      + A 0 2 * A 1 0 * A 2 4 * A 3 1 * A 4 3 - A 0 2 * A 1 0 * A 2 4 * A 3 3 * A 4 1
      - A 0 2 * A 1 1 * A 2 0 * A 3 3 * A 4 4 + A 0 2 * A 1 1 * A 2 0 * A 3 4 * A 4 3
      + A 0 2 * A 1 1 * A 2 3 * A 3 0 * A 4 4 - A 0 2 * A 1 1 * A 2 3 * A 3 4 * A 4 0
      - A 0 2 * A 1 1 * A 2 4 * A 3 0 * A 4 3 + A 0 2 * A 1 1 * A 2 4 * A 3 3 * A 4 0
      + A 0 2 * A 1 3 * A 2 0 * A 3 1 * A 4 4 - A 0 2 * A 1 3 * A 2 0 * A 3 4 * A 4 1
      - A 0 2 * A 1 3 * A 2 1 * A 3 0 * A 4 4 + A 0 2 * A 1 3 * A 2 1 * A 3 4 * A 4 0
      + A 0 2 * A 1 3 * A 2 4 * A 3 0 * A 4 1 - A 0 2 * A 1 3 * A 2 4 * A 3 1 * A 4 0
      - A 0 2 * A 1 4 * A 2 0 * A 3 1 * A 4 3 + A 0 2 * A 1 4 * A 2 0 * A 3 3 * A 4 1
      + A 0 2 * A 1 4 * A 2 1 * A 3 0 * A 4 3 - A 0 2 * A 1 4 * A 2 1 * A 3 3 * A 4 0
      - A 0 2 * A 1 4 * A 2 3 * A 3 0 * A 4 1 + A 0 2 * A 1 4 * A 2 3 * A 3 1 * A 4 0
      - A 0 3 * A 1 0 * A 2 1 * A 3 2 * A 4 4 + A 0 3 * A 1 0 * A 2 1 * A 3 4 * A 4 2
      + A 0 3 * A 1 0 * A 2 2 * A 3 1 * A 4 4 - A 0 3 * A 1 0 * A 2 2 * A 3 4 * A 4 1
      - A 0 3 * A 1 0 * A 2 4 * A 3 1 * A 4 2 + A 0 3 * A 1 0 * A 2 4 * A 3 2 * A 4 1
      + A 0 3 * A 1 1 * A 2 0 * A 3 2 * A 4 4 - A 0 3 * A 1 1 * A 2 0 * A 3 4 * A 4 2
      - A 0 3 * A 1 1 * A 2 2 * A 3 0 * A 4 4 + A 0 3 * A 1 1 * A 2 2 * A 3 4 * A 4 0
      + A 0 3 * A 1 1 * A 2 4 * A 3 0 * A 4 2 - A 0 3 * A 1 1 * A 2 4 * A 3 2 * A 4 0
      - A 0 3 * A 1 2 * A 2 0 * A 3 1 * A 4 4 + A 0 3 * A 1 2 * A 2 0 * A 3 4 * A 4 1
      + A 0 3 * A 1 2 * A 2 1 * A 3 0 * A 4 4 - A 0 3 * A 1 2 * A 2 1 * A 3 4 * A 4 0
      - A 0 3 * A 1 2 * A 2 4 * A 3 0 * A 4 1 + A 0 3 * A 1 2 * A 2 4 * A 3 1 * A 4 0
      + A 0 3 * A 1 4 * A 2 0 * A 3 1 * A 4 2 - A 0 3 * A 1 4 * A 2 0 * A 3 2 * A 4 1
      - A 0 3 * A 1 4 * A 2 1 * A 3 0 * A 4 2 + A 0 3 * A 1 4 * A 2 1 * A 3 2 * A 4 0
      + A 0 3 * A 1 4 * A 2 2 * A 3 0 * A 4 1 - A 0 3 * A 1 4 * A 2 2 * A 3 1 * A 4 0
      + A 0 4 * A 1 0 * A 2 1 * A 3 2 * A 4 3 - A 0 4 * A 1 0 * A 2 1 * A 3 3 * A 4 2
      - A 0 4 * A 1 0 * A 2 2 * A 3 1 * A 4 3 + A 0 4 * A 1 0 * A 2 2 * A 3 3 * A 4 1
      + A 0 4 * A 1 0 * A 2 3 * A 3 1 * A 4 2 - A 0 4 * A 1 0 * A 2 3 * A 3 2 * A 4 1
      - A 0 4 * A 1 1 * A 2 0 * A 3 2 * A 4 3 + A 0 4 * A 1 1 * A 2 0 * A 3 3 * A 4 2
      + A 0 4 * A 1 1 * A 2 2 * A 3 0 * A 4 3 - A 0 4 * A 1 1 * A 2 2 * A 3 3 * A 4 0
      - A 0 4 * A 1 1 * A 2 3 * A 3 0 * A 4 2 + A 0 4 * A 1 1 * A 2 3 * A 3 2 * A 4 0
      + A 0 4 * A 1 2 * A 2 0 * A 3 1 * A 4 3 - A 0 4 * A 1 2 * A 2 0 * A 3 3 * A 4 1
      - A 0 4 * A 1 2 * A 2 1 * A 3 0 * A 4 3 + A 0 4 * A 1 2 * A 2 1 * A 3 3 * A 4 0
      + A 0 4 * A 1 2 * A 2 3 * A 3 0 * A 4 1 - A 0 4 * A 1 2 * A 2 3 * A 3 1 * A 4 0
      - A 0 4 * A 1 3 * A 2 0 * A 3 1 * A 4 2 + A 0 4 * A 1 3 * A 2 0 * A 3 2 * A 4 1
      + A 0 4 * A 1 3 * A 2 1 * A 3 0 * A 4 2 - A 0 4 * A 1 3 * A 2 1 * A 3 2 * A 4 0
      - A 0 4 * A 1 3 * A 2 2 * A 3 0 * A 4 1 + A 0 4 * A 1 3 * A 2 2 * A 3 1 * A 4 0 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, p74_det4, Fin.succAbove]
  ring

theorem p74_det5' (a00 a01 a02 a03 a04 a10 a11 a12 a13 a14 a20 a21 a22 a23 a24 a30 a31 a32 a33 a34 a40 a41 a42 a43 a44 : ℝ) :
    Matrix.det !![a00, a01, a02, a03, a04;
      a10, a11, a12, a13, a14;
      a20, a21, a22, a23, a24;
      a30, a31, a32, a33, a34;
      a40, a41, a42, a43, a44] =
      a00 * a11 * a22 * a33 * a44 - a00 * a11 * a22 * a34 * a43
      - a00 * a11 * a23 * a32 * a44 + a00 * a11 * a23 * a34 * a42
      + a00 * a11 * a24 * a32 * a43 - a00 * a11 * a24 * a33 * a42
      - a00 * a12 * a21 * a33 * a44 + a00 * a12 * a21 * a34 * a43
      + a00 * a12 * a23 * a31 * a44 - a00 * a12 * a23 * a34 * a41
      - a00 * a12 * a24 * a31 * a43 + a00 * a12 * a24 * a33 * a41
      + a00 * a13 * a21 * a32 * a44 - a00 * a13 * a21 * a34 * a42
      - a00 * a13 * a22 * a31 * a44 + a00 * a13 * a22 * a34 * a41
      + a00 * a13 * a24 * a31 * a42 - a00 * a13 * a24 * a32 * a41
      - a00 * a14 * a21 * a32 * a43 + a00 * a14 * a21 * a33 * a42
      + a00 * a14 * a22 * a31 * a43 - a00 * a14 * a22 * a33 * a41
      - a00 * a14 * a23 * a31 * a42 + a00 * a14 * a23 * a32 * a41
      - a01 * a10 * a22 * a33 * a44 + a01 * a10 * a22 * a34 * a43
      + a01 * a10 * a23 * a32 * a44 - a01 * a10 * a23 * a34 * a42
      - a01 * a10 * a24 * a32 * a43 + a01 * a10 * a24 * a33 * a42
      + a01 * a12 * a20 * a33 * a44 - a01 * a12 * a20 * a34 * a43
      - a01 * a12 * a23 * a30 * a44 + a01 * a12 * a23 * a34 * a40
      + a01 * a12 * a24 * a30 * a43 - a01 * a12 * a24 * a33 * a40
      - a01 * a13 * a20 * a32 * a44 + a01 * a13 * a20 * a34 * a42
      + a01 * a13 * a22 * a30 * a44 - a01 * a13 * a22 * a34 * a40
      - a01 * a13 * a24 * a30 * a42 + a01 * a13 * a24 * a32 * a40
      + a01 * a14 * a20 * a32 * a43 - a01 * a14 * a20 * a33 * a42
      - a01 * a14 * a22 * a30 * a43 + a01 * a14 * a22 * a33 * a40
      + a01 * a14 * a23 * a30 * a42 - a01 * a14 * a23 * a32 * a40
      + a02 * a10 * a21 * a33 * a44 - a02 * a10 * a21 * a34 * a43
      - a02 * a10 * a23 * a31 * a44 + a02 * a10 * a23 * a34 * a41
      + a02 * a10 * a24 * a31 * a43 - a02 * a10 * a24 * a33 * a41
      - a02 * a11 * a20 * a33 * a44 + a02 * a11 * a20 * a34 * a43
      + a02 * a11 * a23 * a30 * a44 - a02 * a11 * a23 * a34 * a40
      - a02 * a11 * a24 * a30 * a43 + a02 * a11 * a24 * a33 * a40
      + a02 * a13 * a20 * a31 * a44 - a02 * a13 * a20 * a34 * a41
      - a02 * a13 * a21 * a30 * a44 + a02 * a13 * a21 * a34 * a40
      + a02 * a13 * a24 * a30 * a41 - a02 * a13 * a24 * a31 * a40
      - a02 * a14 * a20 * a31 * a43 + a02 * a14 * a20 * a33 * a41
      + a02 * a14 * a21 * a30 * a43 - a02 * a14 * a21 * a33 * a40
      - a02 * a14 * a23 * a30 * a41 + a02 * a14 * a23 * a31 * a40
      - a03 * a10 * a21 * a32 * a44 + a03 * a10 * a21 * a34 * a42
      + a03 * a10 * a22 * a31 * a44 - a03 * a10 * a22 * a34 * a41
      - a03 * a10 * a24 * a31 * a42 + a03 * a10 * a24 * a32 * a41
      + a03 * a11 * a20 * a32 * a44 - a03 * a11 * a20 * a34 * a42
      - a03 * a11 * a22 * a30 * a44 + a03 * a11 * a22 * a34 * a40
      + a03 * a11 * a24 * a30 * a42 - a03 * a11 * a24 * a32 * a40
      - a03 * a12 * a20 * a31 * a44 + a03 * a12 * a20 * a34 * a41
      + a03 * a12 * a21 * a30 * a44 - a03 * a12 * a21 * a34 * a40
      - a03 * a12 * a24 * a30 * a41 + a03 * a12 * a24 * a31 * a40
      + a03 * a14 * a20 * a31 * a42 - a03 * a14 * a20 * a32 * a41
      - a03 * a14 * a21 * a30 * a42 + a03 * a14 * a21 * a32 * a40
      + a03 * a14 * a22 * a30 * a41 - a03 * a14 * a22 * a31 * a40
      + a04 * a10 * a21 * a32 * a43 - a04 * a10 * a21 * a33 * a42
      - a04 * a10 * a22 * a31 * a43 + a04 * a10 * a22 * a33 * a41
      + a04 * a10 * a23 * a31 * a42 - a04 * a10 * a23 * a32 * a41
      - a04 * a11 * a20 * a32 * a43 + a04 * a11 * a20 * a33 * a42
      + a04 * a11 * a22 * a30 * a43 - a04 * a11 * a22 * a33 * a40
      - a04 * a11 * a23 * a30 * a42 + a04 * a11 * a23 * a32 * a40
      + a04 * a12 * a20 * a31 * a43 - a04 * a12 * a20 * a33 * a41
      - a04 * a12 * a21 * a30 * a43 + a04 * a12 * a21 * a33 * a40
      + a04 * a12 * a23 * a30 * a41 - a04 * a12 * a23 * a31 * a40
      - a04 * a13 * a20 * a31 * a42 + a04 * a13 * a20 * a32 * a41
      + a04 * a13 * a21 * a30 * a42 - a04 * a13 * a21 * a32 * a40
      - a04 * a13 * a22 * a30 * a41 + a04 * a13 * a22 * a31 * a40 := by
  rw [p74_det5]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead]


noncomputable def p74P (x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![4 * (x ^ 2 + 1) ^ 2, 2 * (2 + x ^ 2) * (x ^ 2 + 1), -2 * x * (x ^ 2 + 1),
      2 * (2 + x ^ 2) * (x ^ 2 + 1), 2 * x * (x ^ 2 + 1);
     2 * (2 + x ^ 2) * (x ^ 2 + 1), (x ^ 2 + 1) ^ 2 + 2 * x ^ 4 + 5 * x ^ 2 + 5, -2 * x,
      2 * x ^ 2 + 6, 2 * x * (x ^ 2 + 3);
     -2 * x * (x ^ 2 + 1), -2 * x, (x ^ 2 + 1) ^ 2 + 3 * x ^ 2 + 1, -2 * x * (x ^ 2 + 3),
      2 - 2 * x ^ 2;
     2 * (2 + x ^ 2) * (x ^ 2 + 1), 2 * x ^ 2 + 6, -2 * x * (x ^ 2 + 3),
      (x ^ 2 + 1) ^ 2 + 2 * x ^ 4 + 5 * x ^ 2 + 5, 2 * x;
     2 * x * (x ^ 2 + 1), 2 * x * (x ^ 2 + 3), 2 - 2 * x ^ 2, 2 * x,
      (x ^ 2 + 1) ^ 2 + 3 * x ^ 2 + 1]

theorem p74_detP (x : ℝ) : (p74P x).det =
    4 * x ^ 4 * (3 * x ^ 8 + 22 * x ^ 6 + 51 * x ^ 4 + 48 * x ^ 2 + 16) * (x ^ 2 + 1) ^ 4 := by
  rw [p74P, p74_det5']
  ring

theorem p74_Jmat_eq (j : ℝ) : Jmat j = (Real.pi / (j ^ 4 + 1) ^ 2) • p74P (j ^ 2) := by
  have hu : j ^ 4 + 1 ≠ 0 := by positivity
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Jmat, p74P] <;> field_simp <;> ring

end Arxiv210708521Corrected

open OMA.S_arxiv_2107_08521 Arxiv210708521Corrected Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08521.main := by
  intro j _
  have hu : j ^ 4 + 1 ≠ 0 := by positivity
  rw [p74_Jmat_eq, Matrix.det_smul, p74_detP, Fintype.card_fin]
  first
  | (field_simp; ring)
  | field_simp
