import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_381228

/-- MathOverflow 381228 (pre-screened claim). Let `g_1, ..., g_n` be iid standard Gaussians,
realised as the coordinates of `Measure.pi` of `gaussianReal 0 1` on `Fin n → ℝ`
(a finitely supported coefficient array `a_{n,m}` lives on some `Fin n × Fin n`).
`G = ∑ a_{i,j} g_i g_j` is a degree-2 Gaussian chaos. The claim is that there is an absolute
constant `C` with `E[|G|^(2k)] ≤ C * k^(2k) * (E[|G|^2])^k` for every `k` and every such `G`.

Corrected statement: the constant enters as `C ^ k`, which is what the hypercontractive bound
‖G‖_{L^{2k}} ≲ k ‖G‖_{L²} gives when raised to the power 2k. The original had a single constant `C` for all k, a misprint of
the source (see issue 223147). Everything else is unchanged.
-/
theorem main :
    ∃ C : ℝ, ∀ (n k : ℕ) (a : Fin n → Fin n → ℝ),
      ∫ ω, |∑ i, ∑ j, a i j * ω i * ω j| ^ (2 * k)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
        ≤ C ^ k * (k : ℝ) ^ (2 * k) *
          (∫ ω, |∑ i, ∑ j, a i j * ω i * ω j| ^ 2
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ k := by
  sorry

end OMA.S_mo_381228
