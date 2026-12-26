import OMAStatements.S_mo_138605

import Mathlib

/-!
# Conditional optional sampling on an event of the σ-algebra of S, for bounded stopping times

For C in the σ-algebra of S with S ≤ T on C let S' = S on C and N off C, T' = T on C and N off C. Both are
stopping times bounded by N and S' ≤ T', so optional sampling for the submartingale -Y gives
E[Y_{T'}] ≤ E[Y_{S'}]; the parts off C cancel, hence ∫_C Y_T ≤ ∫_C Y_S. For B in F_t (contained in the σ-algebra
of S because t ≤ S) apply this to C = B ∩ A. The inequality of the integrals over every B in F_t gives the
almost-everywhere inequality of the conditional expectations.
-/

namespace Mo138605Corrected
open OMA.S_mo_138605 MeasureTheory

/-- The time equal to `τ` on `C` and to the constant `N` off `C` is a stopping time, as soon as
`C ∩ {τ ≤ n}` is `F n`-measurable for every `n` and `C` is `F N`-measurable. -/
theorem p397_piecewise {Ω : Type} [m : MeasurableSpace Ω] (F : MeasureTheory.Filtration ℕ m)
    (τ : Ω → WithTop ℕ) (C : Set Ω) [DecidablePred (· ∈ C)] (N : ℕ)
    (h1 : ∀ n : ℕ, MeasurableSet[F n] (C ∩ {ω | τ ω ≤ (n : WithTop ℕ)}))
    (h2 : MeasurableSet[F N] C) :
    MeasureTheory.IsStoppingTime F (C.piecewise τ (fun _ => (N : WithTop ℕ))) := by
  intro n
  by_cases hn : N ≤ n
  · have h3 : {ω | C.piecewise τ (fun _ => (N : WithTop ℕ)) ω ≤ (n : WithTop ℕ)} =
        (C ∩ {ω | τ ω ≤ (n : WithTop ℕ)}) ∪ Cᶜ := by
      ext ω
      by_cases hω : ω ∈ C
      · simp [hω]
      · simp [hω, hn]
    show MeasurableSet[F n] {ω | C.piecewise τ (fun _ => (N : WithTop ℕ)) ω ≤ (n : WithTop ℕ)}
    rw [h3]
    exact (h1 n).union ((F.mono hn _ h2).compl)
  · have h3 : {ω | C.piecewise τ (fun _ => (N : WithTop ℕ)) ω ≤ (n : WithTop ℕ)} =
        C ∩ {ω | τ ω ≤ (n : WithTop ℕ)} := by
      ext ω
      by_cases hω : ω ∈ C
      · simp [hω]
      · simp [hω, hn]
    show MeasurableSet[F n] {ω | C.piecewise τ (fun _ => (N : WithTop ℕ)) ω ≤ (n : WithTop ℕ)}
    rw [h3]
    exact h1 n

/-- Optional stopping on a set of the stopped sigma-algebra, for bounded stopping times. -/
theorem p397_setIntegral {Ω : Type} [m : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (F : MeasureTheory.Filtration ℕ m) (Y : ℕ → Ω → ℝ)
    (hY : MeasureTheory.Supermartingale Y F μ) (S T : Ω → WithTop ℕ)
    (hS : MeasureTheory.IsStoppingTime F S) (hT : MeasureTheory.IsStoppingTime F T) (N : ℕ)
    (hSN : ∀ ω, S ω ≤ (N : WithTop ℕ)) (hTN : ∀ ω, T ω ≤ (N : WithTop ℕ)) (C : Set Ω)
    (hC : MeasurableSet[hS.measurableSpace] C) (hle : ∀ ω ∈ C, S ω ≤ T ω)
    (hiS : MeasureTheory.Integrable (MeasureTheory.stoppedValue Y S) μ)
    (hiT : MeasureTheory.Integrable (MeasureTheory.stoppedValue Y T) μ) :
    ∫ ω in C, MeasureTheory.stoppedValue Y T ω ∂μ ≤
      ∫ ω in C, MeasureTheory.stoppedValue Y S ω ∂μ := by
  classical
  have hCN : MeasurableSet[F N] C := hS.measurableSpace_le_of_le_const hSN C hC
  have hCm : MeasurableSet C := F.le N C hCN
  have hS' : MeasureTheory.IsStoppingTime F (C.piecewise S (fun _ => (N : WithTop ℕ))) :=
    p397_piecewise F S C N (fun n => hC.2 n) hCN
  have hT' : MeasureTheory.IsStoppingTime F (C.piecewise T (fun _ => (N : WithTop ℕ))) := by
    refine p397_piecewise F T C N (fun n => ?_) hCN
    have h3 : C ∩ {ω | T ω ≤ (n : WithTop ℕ)} =
        (C ∩ {ω | S ω ≤ (n : WithTop ℕ)}) ∩ {ω | T ω ≤ (n : WithTop ℕ)} := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, (hle ω h1).trans h2⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [h3]
    exact (hC.2 n).inter (hT n)
  have hle' : C.piecewise S (fun _ => (N : WithTop ℕ)) ≤
      C.piecewise T (fun _ => (N : WithTop ℕ)) := by
    intro ω
    by_cases hω : ω ∈ C
    · simpa [hω] using hle ω hω
    · simp [hω]
  have hbdd : ∀ ω, C.piecewise T (fun _ => (N : WithTop ℕ)) ω ≤ (N : WithTop ℕ) := by
    intro ω
    by_cases hω : ω ∈ C
    · simpa [hω] using hTN ω
    · simp [hω]
  have key := MeasureTheory.Submartingale.expected_stoppedValue_mono hY.neg hS' hT' hle' hbdd
  have e : ∀ τ : Ω → WithTop ℕ,
      MeasureTheory.stoppedValue (-Y) (C.piecewise τ (fun _ => (N : WithTop ℕ))) =
        fun ω => -(C.indicator (MeasureTheory.stoppedValue Y τ) ω + Cᶜ.indicator (Y N) ω) := by
    intro τ
    ext ω
    by_cases hω : ω ∈ C
    · simp [MeasureTheory.stoppedValue, hω]
    · have hu : ((N : ℕ) : WithTop ℕ).untopA = N := rfl
      simp [MeasureTheory.stoppedValue, hω, hu]
  have i1 : ∀ τ : Ω → WithTop ℕ, MeasureTheory.Integrable (MeasureTheory.stoppedValue Y τ) μ →
      ∫ ω, (C.indicator (MeasureTheory.stoppedValue Y τ) ω + Cᶜ.indicator (Y N) ω) ∂μ =
        ∫ ω in C, MeasureTheory.stoppedValue Y τ ω ∂μ + ∫ ω in Cᶜ, Y N ω ∂μ := by
    intro τ hτ
    rw [MeasureTheory.integral_add (hτ.indicator hCm) ((hY.integrable N).indicator hCm.compl),
      MeasureTheory.integral_indicator hCm, MeasureTheory.integral_indicator hCm.compl]
  rw [e S, e T, MeasureTheory.integral_neg, MeasureTheory.integral_neg, neg_le_neg_iff, i1 S hiS,
    i1 T hiT] at key
  linarith

end Mo138605Corrected

open OMA.S_mo_138605 Mo138605Corrected MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_138605.main := by
  intro Ω m μ _ F Y hY t S T A _ hS hT hlt _ hbdd hA hAlt hiS hiT
  obtain ⟨N, hN⟩ := hbdd
  have hFt : F t ≤ hS.measurableSpace :=
    hS.le_measurableSpace_of_const_le (fun ω => (hlt ω).1.le)
  have hAm : MeasurableSet A := hS.measurableSpace_le_of_le (fun ω => (hN ω).1) A hA
  have hf : MeasureTheory.Integrable (A.indicator (MeasureTheory.stoppedValue Y T)) μ :=
    hiT.indicator hAm
  have hg : MeasureTheory.Integrable (A.indicator (MeasureTheory.stoppedValue Y S)) μ :=
    hiS.indicator hAm
  refine MeasureTheory.ae_le_of_ae_le_trim (hm := F.le t) ?_
  refine MeasureTheory.ae_le_of_forall_setIntegral_le
    (MeasureTheory.integrable_condExp.trim (F.le t) MeasureTheory.stronglyMeasurable_condExp)
    (MeasureTheory.integrable_condExp.trim (F.le t) MeasureTheory.stronglyMeasurable_condExp)
    (fun B hB _ => ?_)
  rw [← MeasureTheory.setIntegral_trim (F.le t) MeasureTheory.stronglyMeasurable_condExp hB,
    ← MeasureTheory.setIntegral_trim (F.le t) MeasureTheory.stronglyMeasurable_condExp hB,
    MeasureTheory.setIntegral_condExp (F.le t) hf hB,
    MeasureTheory.setIntegral_condExp (F.le t) hg hB,
    MeasureTheory.setIntegral_indicator hAm, MeasureTheory.setIntegral_indicator hAm]
  exact p397_setIntegral μ F Y hY S T hS hT N (fun ω => (hN ω).1) (fun ω => (hN ω).2) (B ∩ A)
    (MeasurableSet.inter (hFt B hB) hA) (fun ω hω => (hAlt ω hω.2).le) hiS hiT
