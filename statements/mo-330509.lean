import Mathlib

/-!
# Size of a one-factor

The question observes that a one-factor on n vertices has n/2 edges. We
formalize this as 2|E| = n for a finite simple graph in which every vertex
has degree one. This is the relevant color-class count in that special case.

Source: https://mathoverflow.net/questions/330509
Formalization: AI-generated with Codex, submitted by @Genbox.

Corrected statement, following issue 382471: besides the identity for 1-regular graphs, `main` now speaks about
proper edge colourings. `classSizes G c` is the set of sizes of single colour classes over all proper edge
colourings with c colours, and the added part gives its least and greatest element for circulant graphs on
Z/n, n odd, with k generator pairs of full order and the palette of 2k + 1 = Δ + 1 colours: k and (n - 1) / 2.
The family and the values are from a comment by ckpxgfnksd-max in issue 240517. Other graphs are not covered.
-/

namespace OMA.S_mo_330509

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.edgeFinset.card

noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact G.degree v

/-- The sizes of single colour classes over all proper edge colourings of `G` with `c` colours. -/
def classSizes {V : Type*} (G : SimpleGraph V) (c : ℕ) : Set ℕ :=
  {t | ∃ f : Sym2 V → Fin c,
      (∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) → f e₁ ≠ f e₂) ∧
      ∃ i, {e | e ∈ G.edgeSet ∧ f e = i}.ncard = t}

theorem main :
    (∀ n : ℕ, ∀ G : SimpleGraph (Fin n), (∀ v, vertexDegree G v = 1) → 2 * edgeCount G = n) ∧
    ∀ (n k : ℕ) (S : Finset (ZMod n)), Odd n → 1 < n → 0 < k → S.card = k →
      (∀ s ∈ S, IsUnit s ∧ -s ∉ S) →
      IsLeast (classSizes (SimpleGraph.circulantGraph (S : Set (ZMod n))) (2 * k + 1)) k ∧
      IsGreatest (classSizes (SimpleGraph.circulantGraph (S : Set (ZMod n))) (2 * k + 1)) ((n - 1) / 2) := by sorry

end OMA.S_mo_330509