import Mathlib

namespace OMA.S_mo_328482

/-- Lipschitz min implies Lipschitzian argmin?
Source: https://mathoverflow.net/questions/328482

Under the literal global Lipschitz assumption in the question, the answer is yes,
but there are no examples on a nonzero Hilbert space: global Lipschitz continuity
and supercoercivity force the space to be trivial. We state this stronger fact
explicitly as well as the requested Lipschitz conclusion. Supercoercivity means
that outside a sufficiently large ball the function exceeds every linear rate.
`g` is the unique argmin map and `m` is the minimum-value map.

Changed statement, following issue 268812: "Lipschitz" is read as locally Lipschitz for `f`, for the minimum-value map
`m` and for the argmin map `g` (the reading asked about in a comment on the question, since global Lipschitz
continuity and supercoercivity are incompatible), and the conjunct `Subsingleton X`, which belongs to the literal
reading described above, is dropped. Nothing else is changed. In this reading the answer is no; see the proof file.
-/
theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X],
      ∀ (f : X × X → ℝ) (g : X → X) (m : X → ℝ),
      LocallyLipschitz f →
      (∀ C : ℝ, ∃ R : ℝ, ∀ z : X × X, R ≤ ‖z‖ → C * ‖z‖ ≤ f z) →
      ConvexOn ℝ Set.univ f →
      (∀ y x : X, f (g y, y) ≤ f (x, y)) →
      (∀ y x : X, f (x, y) ≤ f (g y, y) → x = g y) →
      (∀ y : X, m y = f (g y, y)) →
      LocallyLipschitz m →
      LocallyLipschitz g := by sorry

end OMA.S_mo_328482
