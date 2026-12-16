import OMAStatements.S_mo_435668

import Mathlib

/-!
# MathOverflow 435668: Martin's Axiom implies 2^κ = 2^ℵ₀ for ℵ₀ ≤ κ < 2^ℵ₀ (Martin–Solovay)

Almost-disjoint coding: every subset of κ is coded by a set of natural numbers.
-/

namespace MO435668Corrected
open OMA.S_mo_435668

def adcPre (f : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map f

def adcSet (f : ℕ → Bool) : Set ℕ := Set.range (fun n => Encodable.encode (adcPre f n))

theorem adcPre_length (f : ℕ → Bool) (n : ℕ) : (adcPre f n).length = n := by
  simp only [adcPre, List.length_map, List.length_range]

theorem adcPre_getElem (f : ℕ → Bool) {n N : ℕ} (h : N < n) : (adcPre f n)[N]? = some (f N) := by
  simp only [adcPre, List.getElem?_map, List.getElem?_range h, Option.map_some]

theorem adcSet_infinite (f : ℕ → Bool) : (adcSet f).Infinite := by
  apply Set.infinite_range_of_injective
  intro n m h
  have h2 := congrArg List.length (Encodable.encode_injective h)
  simpa only [adcPre_length] using h2

theorem adcSet_ad {f g : ℕ → Bool} (hfg : f ≠ g) : (adcSet f ∩ adcSet g).Finite := by
  obtain ⟨N, hN⟩ := Function.ne_iff.mp hfg
  apply ((Set.finite_Iic N).image (fun n => Encodable.encode (adcPre f n))).subset
  rintro x ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have hpre : adcPre g m = adcPre f n := Encodable.encode_injective hm
  have hnm : m = n := by
    have h2 := congrArg List.length hpre
    simpa only [adcPre_length] using h2
  subst hnm
  refine ⟨m, ?_, rfl⟩
  by_contra hlt
  rw [Set.mem_Iic, not_le] at hlt
  apply hN
  have h3 := congrArg (fun l => l[N]?) hpre
  simp only [adcPre_getElem _ hlt] at h3
  exact (Option.some.inj h3).symm

structure AdcCond {K : Type} (A : K → Set ℕ) (X : Set K) : Type where
  s : Finset ℕ
  F : Finset K
  hF : ∀ α ∈ F, α ∉ X

def AdcLe {K : Type} {A : K → Set ℕ} {X : Set K} (q p : AdcCond A X) : Prop :=
  p.s ⊆ q.s ∧ p.F ⊆ q.F ∧ ∀ α ∈ p.F, ∀ m ∈ q.s, m ∈ A α → m ∈ p.s

instance adcPartialOrder {K : Type} (A : K → Set ℕ) (X : Set K) : PartialOrder (AdcCond A X) where
  le := AdcLe
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ hm _ => hm⟩
  le_trans r q p hrq hqp := ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1,
    fun α hα m hm hmA => hqp.2.2 α hα m (hrq.2.2 α (hqp.2.1 hα) m hm hmA) hmA⟩
  le_antisymm p q hpq hqp := by
    obtain ⟨s, F, hF⟩ := p
    obtain ⟨s', F', hF'⟩ := q
    have h1 : s = s' := Finset.Subset.antisymm hqp.1 hpq.1
    have h2 : F = F' := Finset.Subset.antisymm hqp.2.1 hpq.2.1
    subst h1
    subst h2
    rfl

instance adcNonempty {K : Type} (A : K → Set ℕ) (X : Set K) : Nonempty (AdcCond A X) :=
  ⟨⟨∅, ∅, fun α hα => absurd hα (Finset.notMem_empty α)⟩⟩

theorem adc_le_iff {K : Type} {A : K → Set ℕ} {X : Set K} (q p : AdcCond A X) :
    q ≤ p ↔ (p.s ⊆ q.s ∧ p.F ⊆ q.F ∧ ∀ α ∈ p.F, ∀ m ∈ q.s, m ∈ A α → m ∈ p.s) := Iff.rfl

theorem adc_ccc {K : Type} (A : K → Set ℕ) (X : Set K) : IsCCC (AdcCond A X) := by
  classical
  intro S hS
  have hinj : Set.InjOn (fun p : AdcCond A X => p.s) S := by
    intro p hp q hq hpq0
    have hpq : p.s = q.s := hpq0
    by_contra hne
    apply hS p hp q hq hne
    refine ⟨⟨p.s, p.F ∪ q.F, ?_⟩, ?_, ?_⟩
    · intro α hα
      rcases Finset.mem_union.mp hα with h | h
      · exact p.hF α h
      · exact q.hF α h
    · exact (adc_le_iff _ _).mpr ⟨Finset.Subset.refl _, Finset.subset_union_left,
        fun _ _ m hm _ => hm⟩
    · exact (adc_le_iff _ _).mpr ⟨(Finset.Subset.antisymm_iff.mp hpq).2, Finset.subset_union_right,
        fun _ _ m hm _ => (Finset.Subset.antisymm_iff.mp hpq).1 hm⟩
  exact (Set.mapsTo_univ _ _).countable_of_injOn hinj Set.countable_univ

def adcD {K : Type} (A : K → Set ℕ) (X : Set K) : K ⊕ (K × ℕ) → Set (AdcCond A X)
  | Sum.inl α => {p | α ∈ X ∨ α ∈ p.F}
  | Sum.inr βn => {p | βn.1 ∉ X ∨ ∃ m ∈ p.s, βn.2 ≤ m ∧ m ∈ A βn.1}

theorem adcD_dense {K : Type} (A : K → Set ℕ) (X : Set K) (hAinf : ∀ β, (A β).Infinite)
    (hAD : ∀ α β, α ≠ β → (A α ∩ A β).Finite) (i : K ⊕ (K × ℕ)) : IsDense (adcD A X i) := by
  classical
  intro p
  rcases i with α | ⟨β, n⟩
  · by_cases hα : α ∈ X
    · exact ⟨p, Or.inl hα, le_refl p⟩
    · refine ⟨⟨p.s, insert α p.F, ?_⟩, Or.inr (Finset.mem_insert_self α p.F), ?_⟩
      · intro γ hγ
        rcases Finset.mem_insert.mp hγ with h | h
        · rw [h]
          exact hα
        · exact p.hF γ h
      · exact (adc_le_iff _ _).mpr ⟨Finset.Subset.refl _, Finset.subset_insert α p.F,
          fun _ _ m hm _ => hm⟩
  · by_cases hβ : β ∈ X
    · have hT : (⋃ α ∈ (p.F : Set K), A β ∩ A α).Finite :=
        Set.Finite.biUnion p.F.finite_toSet
          (fun α hα => hAD β α (fun h => p.hF α hα (h ▸ hβ)))
      obtain ⟨m, hm, hnm⟩ := ((hAinf β).sdiff hT).exists_gt n
      refine ⟨⟨insert m p.s, p.F, p.hF⟩, Or.inr ⟨m, Finset.mem_insert_self m p.s, le_of_lt hnm, hm.1⟩, ?_⟩
      refine (adc_le_iff _ _).mpr ⟨Finset.subset_insert m p.s, Finset.Subset.refl _,
        fun α hα m' hm' hm'A => ?_⟩
      rcases Finset.mem_insert.mp hm' with h | h
      · rw [h] at hm'A
        exact absurd (Set.mem_biUnion (Finset.mem_coe.mpr hα) (show m ∈ A β ∩ A α from ⟨hm.1, hm'A⟩)) hm.2
      · exact h
    · exact ⟨p, Or.inl hβ, le_refl p⟩

theorem adc_code {K : Type} (A : K → Set ℕ) (hAinf : ∀ β, (A β).Infinite)
    (hAD : ∀ α β, α ≠ β → (A α ∩ A β).Finite) (hMA : MartinsAxiom)
    (hK : Cardinal.mk (K ⊕ (K × ℕ)) < (2 : Cardinal.{0}) ^ Cardinal.aleph0) (X : Set K) :
    ∃ d : Set ℕ, ∀ β, β ∈ X ↔ (d ∩ A β).Infinite := by
  obtain ⟨G, ⟨_, hdir, _⟩, hmeet⟩ :=
    hMA (AdcCond A X) (adc_ccc A X) (K ⊕ (K × ℕ)) hK (adcD A X) (adcD_dense A X hAinf hAD)
  refine ⟨{m | ∃ p ∈ G, m ∈ p.s}, fun β => ⟨fun hβ => ?_, fun hinf => ?_⟩⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hpG, hpD⟩ := hmeet (Sum.inr (β, a + 1))
    change β ∉ X ∨ ∃ m ∈ p.s, a + 1 ≤ m ∧ m ∈ A β at hpD
    rcases hpD with h | ⟨m, hm, ham, hmA⟩
    · exact absurd hβ h
    · exact ⟨m, ⟨⟨p, hpG, hm⟩, hmA⟩, ham⟩
  · by_contra hβ
    obtain ⟨p, hpG, hpD⟩ := hmeet (Sum.inl β)
    change β ∈ X ∨ β ∈ p.F at hpD
    rcases hpD with h | hβF
    · exact hβ h
    · apply hinf
      apply (p.s.finite_toSet).subset
      rintro m ⟨⟨q, hqG, hmq⟩, hmA⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hdir p hpG q hqG
      exact ((adc_le_iff r p).mp hrp).2.2 β hβF m (((adc_le_iff r q).mp hrq).1 hmq) hmA

theorem adc_main (hMA : MartinsAxiom) (K : Type) (hκ : Cardinal.aleph0 ≤ Cardinal.mk K)
    (hκc : Cardinal.mk K < (2 : Cardinal.{0}) ^ Cardinal.aleph0) :
    (2 : Cardinal.{0}) ^ Cardinal.mk K = (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
  have hc : (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.mk (ℕ → Bool) := by
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat]
  have hset : (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
  obtain ⟨e⟩ := (Cardinal.le_def K (ℕ → Bool)).mp (hκc.le.trans_eq hc)
  have hAD : ∀ α β : K, α ≠ β → (adcSet (e α) ∩ adcSet (e β)).Finite :=
    fun α β h => adcSet_ad (fun h' => h (e.injective h'))
  have hsum : Cardinal.mk (K ⊕ (K × ℕ)) < (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
    simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat]
    rw [Cardinal.mul_aleph0_eq hκ, Cardinal.add_eq_self hκ]
    exact hκc
  have hcode := fun X => adc_code (fun α => adcSet (e α)) (fun β => adcSet_infinite (e β)) hAD hMA hsum X
  choose d hd using hcode
  apply le_antisymm
  · rw [← Cardinal.mk_set, hset]
    apply Cardinal.mk_le_of_injective (f := d)
    intro X Y hXY
    ext β
    rw [hd X β, hd Y β, hXY]
  · exact Cardinal.power_le_power_left two_ne_zero hκ

end MO435668Corrected

open OMA.S_mo_435668 MO435668Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_435668.main := by
  intro hMA κ
  refine Cardinal.inductionOn κ (fun K => ?_)
  intro hκ hκc
  exact adc_main hMA K hκ hκc
