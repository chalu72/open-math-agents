import OMAStatements.S_mo_223262

import Mathlib

/-!
# The Hewitt–Marczewski–Pondiczery theorem with its converse (MathOverflow 223262, corrected)

`hmp`: if X is separable and #I ≤ 𝔠, then X^I is separable (no separation axiom needed). Embed I into the binary
sequences ℕ → Bool, take a dense sequence u in X, and for n and g : (Fin n → Bool) → ℕ let F(n, g)(i) = u(g(prefix
of length n of the sequence of i)). The family is countable. A basic open box restricts finitely many coordinates;
choose n so that their prefixes are distinct and g sending each prefix to an index of u inside the box.
`p291_conv`: if X is Hausdorff with two points a ≠ b and X^I has a countable dense set D, separate a and b by
disjoint open U, V; the map i ↦ {d ∈ D | d i ∈ U} is injective, because for i ≠ j the open set
{f | f i ∈ U, f j ∈ V} meets D. Hence #I ≤ 2^#D ≤ 𝔠.
`p291_t2_needed`: without the Hausdorff hypothesis the equivalence fails (two-point indiscrete space,
I = Set (Set ℕ)).
-/

namespace Mo223262Corrected
open OMA.S_mo_223262

/-- The countable family of the Hewitt-Marczewski-Pondiczery theorem: a point of `I → X` given by
a depth `n` and a map `g` from the binary words of length `n` to indices of the sequence `u`; the
coordinate `i` only looks at the first `n` binary digits of `φ i`. -/
def p291_F {I X : Type} (φ : I → ℕ → Bool) (u : ℕ → X)
    (t : Σ n : ℕ, ((Fin n → Bool) → ℕ)) : I → X :=
  fun i => u (t.2 (fun k => φ i k))

/-- Finitely many distinct binary sequences are separated by their prefixes of some length `n`. -/
theorem p291_sep {I : Type} (φ : I → ℕ → Bool) (hφ : Function.Injective φ) (J : Finset I) :
    ∃ n : ℕ, ∀ a ∈ J, ∀ b ∈ J,
      (fun k : Fin n => φ a k) = (fun k : Fin n => φ b k) → a = b := by
  have H : ∀ a b : I, ∃ k : ℕ, a ≠ b → φ a k ≠ φ b k := by
    intro a b
    by_cases hab : a = b
    · exact ⟨0, fun h => absurd hab h⟩
    · have h1 : φ a ≠ φ b := fun h => hab (hφ h)
      obtain ⟨k, hk⟩ := Function.ne_iff.1 h1
      exact ⟨k, fun _ => hk⟩
  choose d hd using H
  refine ⟨(J ×ˢ J).sup (fun p : I × I => d p.1 p.2) + 1, ?_⟩
  intro a ha b hb hEq
  by_contra hab
  have h1 : d a b ≤ (J ×ˢ J).sup (fun p : I × I => d p.1 p.2) :=
    Finset.le_sup (f := fun p : I × I => d p.1 p.2) (b := (a, b))
      (Finset.mem_product.2 ⟨ha, hb⟩)
  have h2 : φ a (d a b) = φ b (d a b) :=
    congrFun hEq ⟨d a b, Nat.lt_succ_of_le h1⟩
  exact hd a b hab h2

/-- The family `p291_F` is dense in the product. -/
theorem p291_dense {I X : Type} [TopologicalSpace X] (φ : I → ℕ → Bool)
    (hφ : Function.Injective φ) (u : ℕ → X) (hu : DenseRange u) :
    Dense (Set.range (p291_F φ u)) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨f, hf⟩
  obtain ⟨J, v, hv, hsub⟩ := isOpen_pi_iff.1 hU f hf
  have H : ∀ a : I, ∃ m : ℕ, a ∈ J → u m ∈ v a := by
    intro a
    by_cases ha : a ∈ J
    · obtain ⟨m, hm⟩ := hu.exists_mem_open (hv a ha).1 ⟨f a, (hv a ha).2⟩
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose m hm using H
  obtain ⟨n, hn⟩ := p291_sep φ hφ J
  have hg : ∃ g : (Fin n → Bool) → ℕ, ∀ a ∈ J, g (fun k : Fin n => φ a k) = m a := by
    classical
    refine ⟨fun p => if h : ∃ a, a ∈ J ∧ (fun k : Fin n => φ a k) = p
      then m (Classical.choose h) else 0, ?_⟩
    intro a ha
    have h : ∃ a', a' ∈ J ∧ (fun k : Fin n => φ a' k) = (fun k : Fin n => φ a k) :=
      ⟨a, ha, rfl⟩
    show dite (∃ a', a' ∈ J ∧ (fun k : Fin n => φ a' k) = (fun k : Fin n => φ a k))
      (fun h => m (Classical.choose h)) (fun _ => 0) = m a
    rw [dif_pos h, hn _ (Classical.choose_spec h).1 a ha (Classical.choose_spec h).2]
  obtain ⟨g, hg⟩ := hg
  refine ⟨p291_F φ u ⟨n, g⟩, hsub (Set.mem_pi.2 fun a ha => ?_), Set.mem_range_self _⟩
  show u (g (fun k : Fin n => φ a k)) ∈ v a
  rw [hg a (Finset.mem_coe.1 ha)]
  exact hm a (Finset.mem_coe.1 ha)

/-- Hewitt-Marczewski-Pondiczery: a power of a separable space with at most continuum many
factors is separable. -/
theorem hmp (I X : Type) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    (h : Cardinal.mk I ≤ Cardinal.continuum) : TopologicalSpace.SeparableSpace (I → X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : Subsingleton (I → X) := ⟨fun f g => funext fun i => isEmptyElim (f i)⟩
    have : Finite (I → X) := Finite.of_subsingleton
    infer_instance
  · obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
    have h2 : Cardinal.mk I ≤ Cardinal.mk (ℕ → Bool) := by
      rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
      exact h
    obtain ⟨φ⟩ := (Cardinal.le_def I (ℕ → Bool)).1 h2
    exact ⟨⟨Set.range (p291_F φ u), Set.countable_range _,
      p291_dense φ φ.injective u hu⟩⟩

/-- The converse: if a power of a Hausdorff space with two distinct points is separable, then
there are at most continuum many factors. -/
theorem p291_conv (I X : Type) [TopologicalSpace X] [T2Space X] (a b : X) (hab : a ≠ b)
    [TopologicalSpace.SeparableSpace (I → X)] : Cardinal.mk I ≤ Cardinal.continuum := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (I → X)
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have hinj : Function.Injective (fun i : I => {d : D | d.1 i ∈ U}) := by
    intro i j hij
    by_contra hne
    have hW : IsOpen {f : I → X | f i ∈ U ∧ f j ∈ V} :=
      (hU.preimage (continuous_apply i)).inter (hV.preimage (continuous_apply j))
    have hWne : {f : I → X | f i ∈ U ∧ f j ∈ V}.Nonempty := by
      refine ⟨Function.update (fun _ => a) j b, ?_, ?_⟩
      · show Function.update (fun _ => a) j b i ∈ U
        rw [Function.update_of_ne hne]
        exact haU
      · show Function.update (fun _ => a) j b j ∈ V
        rw [Function.update_self]
        exact hbV
    obtain ⟨d, hdD, hdW⟩ := hDd.exists_mem_open hW hWne
    have h1 : (⟨d, hdD⟩ : D) ∈ {d : D | d.1 i ∈ U} := hdW.1
    have hij' : {d : D | d.1 i ∈ U} = {d : D | d.1 j ∈ U} := hij
    rw [hij'] at h1
    exact Set.disjoint_left.1 hUV h1 hdW.2
  have h1 : Cardinal.mk I ≤ Cardinal.mk (Set D) := Cardinal.mk_le_of_injective hinj
  have h2 : Cardinal.mk D ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.2 hDc
  calc Cardinal.mk I ≤ Cardinal.mk (Set D) := h1
    _ = 2 ^ Cardinal.mk D := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left two_ne_zero h2
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

/-- A two-point type, used with the indiscrete topology in the side fact below. -/
inductive P291Two : Type
  | a : P291Two
  | b : P291Two

/-- The indiscrete topology on the two-point type. -/
instance p291_topTwo : TopologicalSpace P291Two := ⊤

/-- The indiscrete two-point space is separable. -/
theorem p291_two_sep : TopologicalSpace.SeparableSpace P291Two := by
  refine ⟨⟨{P291Two.a}, Set.countable_singleton _, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with h | h
  · rw [h] at hx
    exact absurd hx (Set.notMem_empty _)
  · exact ⟨P291Two.a, by rw [h]; exact Set.mem_univ _, Set.mem_singleton _⟩

/-- Every power of the indiscrete two-point space is separable. -/
theorem p291_indisc_sep (I : Type) : TopologicalSpace.SeparableSpace (I → P291Two) := by
  refine ⟨⟨{fun _ => P291Two.a}, Set.countable_singleton _, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨f, hf⟩
  obtain ⟨J, v, hv, hsub⟩ := isOpen_pi_iff.1 hU f hf
  refine ⟨fun _ => P291Two.a, hsub (Set.mem_pi.2 fun i hi => ?_), Set.mem_singleton _⟩
  rcases (TopologicalSpace.isOpen_top_iff (v i)).1 (hv i (Finset.mem_coe.1 hi)).1 with h | h
  · have h1 := (hv i (Finset.mem_coe.1 hi)).2
    rw [h] at h1
    exact absurd h1 (Set.notMem_empty _)
  · rw [h]
    exact Set.mem_univ _

/-- Side fact: without the Hausdorff hypothesis the corrected equivalence fails (the indiscrete
two-point space and an index type of cardinality `2 ^ 𝔠`). -/
theorem p291_t2_needed :
    ¬ ∀ (I X : Type) [TopologicalSpace X], TopologicalSpace.SeparableSpace X →
      (∃ a b : X, a ≠ b) →
      (TopologicalSpace.SeparableSpace (I → X) ↔ Cardinal.mk I ≤ Cardinal.continuum) := by
  intro H
  have h1 : Cardinal.mk (Set (Set ℕ)) ≤ Cardinal.continuum :=
    (H (Set (Set ℕ)) P291Two p291_two_sep
      ⟨P291Two.a, P291Two.b, fun h => P291Two.noConfusion h⟩).1 (p291_indisc_sep _)
  rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0] at h1
  exact not_le.2 (Cardinal.cantor Cardinal.continuum) h1

end Mo223262Corrected

open OMA.S_mo_223262 Mo223262Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_223262.main := by
  intro I X _ _ hsep hab
  obtain ⟨a, b, hab⟩ := hab
  have := hsep
  exact ⟨fun hs => by have := hs; exact p291_conv I X a b hab, fun h => hmp I X h⟩
