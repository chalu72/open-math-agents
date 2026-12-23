import Mathlib

/-!
# A nonclosed weak graph limit of symmetric operators
Source: https://mathoverflow.net/questions/105792

The post asks for an example of symmetric operators whose weak graph limit exists as an
operator and is not closed. We use bounded rank-two operators on complex
square-summable sequences with two coordinate sets. The limit acts by zero on its dense
nonclosed domain. The graph relation uses norm convergence of the input and weak convergence of the
output along the entire sequence, as defined by Reed and Simon, volume I, revised edition,
p. 294. The assertion in that edition and the comment on the post give no example.

Corrected statement: in `weakGraph` the inputs converge in norm and only the outputs converge weakly, which is the
definition of the weak graph limit (Reed and Simon; arXiv:2509.17687, Definition 8). The original required only weak
convergence of the inputs (see issue 346460). `main` is unchanged.
-/

namespace OMA.S_mo_105792

open Filter
open scoped Topology

noncomputable abbrev H := lp (fun _ : ℕ ⊕ ℕ => ℂ) 2

def weakGraph (A : ℕ → H →L[ℂ] H) : Set (H × H) :=
  {p | ∃ u : ℕ → H,
    Tendsto u atTop (𝓝 p.1) ∧
    Tendsto (fun n => toWeakSpace ℂ H (A n (u n))) atTop (𝓝 (toWeakSpace ℂ H p.2))}

theorem main : ∃ (A : ℕ → H →L[ℂ] H) (B : H →ₗ.[ℂ] H),
    (∀ n, (A n).toLinearMap.IsSymmetric) ∧ Dense (B.domain : Set H) ∧
    weakGraph A = (B.graph : Set (H × H)) ∧ ¬ IsClosed (B.graph : Set (H × H)) := by
  sorry

end OMA.S_mo_105792
