import Mathlib

/-!
# Fundamental weights of parabolic sub-root systems are not far from dominant

Source: https://mathoverflow.net/questions/294278
-- Credit: @max-otc

Let `Φ` be a crystallographic (reduced) root system with simple roots `α_j` (a base `b`).
For `I ⊆ [n]` let `Φ_I` be the parabolic sub-root system with simple roots `α_i`, `i ∈ I`.
The question's claim concerns `u ∈ Span_ℝ {α_i : i ∈ I}` that is zero or a minuscule weight of
`Φ_I` and asserts `⟨u, α_j^∨⟩ > -2` for all `j ∈ [n]`. That claim is true, and the answer
confirms it. The comments replace "zero or minuscule" by "fundamental weight of `Φ_I`" and
report that this variant is false (counterexamples in `F_4`, `E_7`, `E_8`).

The statement below is the question's claim: `u` lies in the span of `α_i` (`i ∈ I`), and
`⟨u, α^∨⟩ ∈ {0, 1}` for every `α ∈ Φ_I^+`, i.e. for every root in the `ℕ`-span of the `α_i`, `i ∈ I`.
The claim is then `⟨u, α_j^∨⟩ > -2` for every simple root `α_j` of `Φ`.

Conventions: `RootPairing` over `ℝ` with finite index type, crystallographic and reduced;
`b` is a base, so `b.support` indexes the simple roots; coroots are `P.coroot' j`, with the
pairing `⟨u, α_j^∨⟩ = P.coroot' j u`.

Corrected statement, following issue 199358: `main` has the question's own hypothesis (zero or a minuscule
weight of `Φ_I`) in place of the refuted fundamental-weight variant; `j₀` is gone. The positive roots of `Φ_I`
are encoded as the roots in the `AddSubmonoid.closure` of the simple roots `α_i`, `i ∈ I`; the proof file shows
that these are exactly the roots that are positive for `b` and lie in the real span of the `α_i`, `i ∈ I`.
Everything else is unchanged. The corrected statement is true; see the proof file.
-/

namespace OMA.S_mo_294278

theorem main :
    ∀ (ι : Type) [Finite ι] [DecidableEq ι] (M N : Type)
      [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
      (b : P.Base) (I : Finset ι) (u : M),
      I ⊆ b.support →
      u ∈ Submodule.span ℝ ((fun i => P.root i) '' (I : Set ι)) →
      (∀ k : ι, P.root k ∈ AddSubmonoid.closure ((fun i => P.root i) '' (I : Set ι)) →
          P.coroot' k u = 0 ∨ P.coroot' k u = 1) →
      ∀ j ∈ b.support, (-2 : ℝ) < P.coroot' j u := by
  sorry

end OMA.S_mo_294278
