import OMAStatements.S_mo_435107

import Mathlib

/-!
# mo-435107: finite trees are deformation retracts of the disk; not every infinite tree is

Infinite part: a retract of the disk is compact, and the realization of a ray carries an unbounded continuous function.
Finite part: by induction on the number of edges, deleting a leaf, with two invariants: the realization is a retract of
some R^I (I finite), and it has an injective continuous drawing in the plane with a free square at every vertex. Then the
drawing is a closed embedding, the Tietze extension theorem gives the retraction of the disk, and the straight-line
homotopy is fixed on the image.
-/

namespace Mo435107Corrected
open OMA.S_mo_435107

abbrev p520_ray.{u1, v1} : TopGraph.{u1, v1} where
  Vertex := ULift.{u1} ℕ
  Edge := ULift.{v1} ℕ
  source := fun e => ULift.up (ULift.down e)
  target := fun e => ULift.up (ULift.down e + 1)

def p520_pos.{u1, v1} : (p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge → ℕ :=
  Sum.elim (fun a => 2 * ULift.down (α := ℕ) a) (fun e => 2 * ULift.down (α := ℕ) e + 1)

theorem p520_pos_inj.{u1, v1} (x y : (p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge)
    (h : p520_pos x = p520_pos y) : x = y := by
  rcases x with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩ <;> rcases y with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩ <;>
    simp only [p520_pos, Sum.elim_inl, Sum.elim_inr] at h
  · have : a = b := by omega
    rw [this]
  · omega
  · omega
  · have : a = b := by omega
    rw [this]

theorem p520_adj.{u1, v1} (x y : (p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge) :
    (p520_ray.{u1, v1}).incidenceGraph.Adj x y ↔
      (p520_pos x + 1 = p520_pos y ∨ p520_pos y + 1 = p520_pos x) := by
  unfold TopGraph.incidenceGraph
  rw [SimpleGraph.fromRel_adj]
  rcases x with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩ <;> rcases y with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
  · simp only [ne_eq, Sum.inl.injEq, ULift.up.injEq, TopGraph.incidenceAdj, or_self, and_false, p520_pos,
      Sum.elim_inl, false_iff, not_or]
    omega
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, TopGraph.incidenceAdj, ULift.ext_iff, or_self, true_and,
      p520_pos, Sum.elim_inl, Sum.elim_inr, Nat.add_right_cancel_iff, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
      or_false]
    omega
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, TopGraph.incidenceAdj, ULift.ext_iff, or_self, true_and,
      p520_pos, Sum.elim_inr, Sum.elim_inl, Nat.add_right_cancel_iff, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
      or_false]
    omega
  · simp only [ne_eq, Sum.inr.injEq, ULift.up.injEq, TopGraph.incidenceAdj, or_self, and_false, p520_pos,
      Sum.elim_inr, Nat.add_right_cancel_iff, false_iff, not_or]
    omega

theorem p520_ray_acyclic.{u1, v1} : (p520_ray.{u1, v1}).incidenceGraph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have hab' := (p520_adj a b).1 hab
  have key : ∀ (x y : (p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge),
      ((p520_ray.{u1, v1}).incidenceGraph.deleteEdges {s(a, b)}).Walk x y →
      (p520_pos x ≤ min (p520_pos a) (p520_pos b) ↔ p520_pos y ≤ min (p520_pos a) (p520_pos b)) := by
    intro x y p
    induction p with
    | nil => exact Iff.rfl
    | cons h p ih =>
      rename_i x0 z0 y0
      rw [← ih]
      rw [SimpleGraph.deleteEdges_adj] at h
      obtain ⟨h1, h2⟩ := h
      have h1' := (p520_adj x0 z0).1 h1
      by_contra hcon
      apply h2
      have hx : (p520_pos x0 = p520_pos a ∧ p520_pos z0 = p520_pos b) ∨
          (p520_pos x0 = p520_pos b ∧ p520_pos z0 = p520_pos a) := by omega
      rcases hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [p520_pos_inj _ _ e1, p520_pos_inj _ _ e2]
        exact Set.mem_singleton _
      · rw [p520_pos_inj _ _ e1, p520_pos_inj _ _ e2]
        exact Sym2.eq_swap
  have := key a b w
  omega

theorem p520_ray_reach.{u1, v1} : ∀ (n : ℕ) (x : (p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge), p520_pos x = n →
    (p520_ray.{u1, v1}).incidenceGraph.Reachable (Sum.inl (ULift.up 0)) x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = Sum.inl (ULift.up 0) := p520_pos_inj _ _ (by rw [hx]; rfl)
    rw [this]
  | succ n ih =>
    intro x hx
    have hy : ∃ y : (p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge, p520_pos y = n := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · exact ⟨Sum.inl (ULift.up k), by rw [hk]; rfl⟩
      · exact ⟨Sum.inr (ULift.up k), by rw [hk]; rfl⟩
    obtain ⟨y, hy⟩ := hy
    have hadj : (p520_ray.{u1, v1}).incidenceGraph.Adj y x := (p520_adj y x).2 (Or.inl (by omega))
    exact (ih y hy).trans hadj.reachable

theorem p520_ray_tree.{u1, v1} : (p520_ray.{u1, v1}).IsTree := by
  refine ⟨?_, ?_, p520_ray_acyclic⟩
  · intro e h
    have := congrArg ULift.down h
    simp only at this
    omega
  · have : Nonempty ((p520_ray.{u1, v1}).Vertex ⊕ (p520_ray.{u1, v1}).Edge) :=
      ⟨Sum.inl (ULift.up 0)⟩
    refine ⟨fun x y => ?_⟩
    exact (p520_ray_reach _ x rfl).symm.trans (p520_ray_reach _ y rfl)

theorem p520_compact.{u1, v1} (G : TopGraph.{u1, v1}) (h : G.IsDeformationRetractInDisk) :
    CompactSpace G.Realization := by
  obtain ⟨e, -, r, hr, -⟩ := h
  have : CompactSpace ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hs : Function.Surjective r := fun x => ⟨e x, by
    have := congrArg (fun f : C(G.Realization, G.Realization) => f x) hr
    exact this⟩
  exact hs.compactSpace r.continuous

def p520_rh.{u1, v1} :
    (p520_ray.{u1, v1}).Vertex ⊕ ((p520_ray.{u1, v1}).Edge × TopGraph.Interval) → ℝ :=
  Sum.elim (fun a => ((ULift.down (α := ℕ) a : ℕ) : ℝ))
    (fun p => ((ULift.down (α := ℕ) p.1 : ℕ) : ℝ) + (p.2 : ℝ))

theorem p520_rh_resp.{u1, v1} (x y : (p520_ray.{u1, v1}).Vertex ⊕ ((p520_ray.{u1, v1}).Edge × TopGraph.Interval))
    (hxy : Relation.EqvGen (p520_ray.{u1, v1}).GlueStep x y) : p520_rh x = p520_rh y := by
  induction hxy with
  | rel x y h =>
    rcases h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · simp only [p520_rh, p520_ray, Sum.elim_inl, Sum.elim_inr, TopGraph.zeroI, add_zero]
    · simp only [p520_rh, p520_ray, Sum.elim_inl, Sum.elim_inr, TopGraph.oneI, Nat.cast_add, Nat.cast_one]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

def p520_F.{u1, v1} : (p520_ray.{u1, v1}).Realization → ℝ :=
  Quotient.lift p520_rh (fun x y hxy => p520_rh_resp x y hxy)

theorem p520_F_cont.{u1, v1} : Continuous (p520_F.{u1, v1}) := by
  let : TopologicalSpace (p520_ray.{u1, v1}).Vertex := ⊥
  let : TopologicalSpace (p520_ray.{u1, v1}).Edge := ⊥
  have : DiscreteTopology (p520_ray.{u1, v1}).Vertex := ⟨rfl⟩
  have : DiscreteTopology (p520_ray.{u1, v1}).Edge := ⟨rfl⟩
  refine continuous_coinduced_dom.2 ?_
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact continuous_of_discreteTopology
  · refine continuous_prod_of_discrete_left.2 (fun e => ?_)
    exact (continuous_const.add continuous_subtype_val :
      Continuous fun t : TopGraph.Interval => ((ULift.down (α := ℕ) e : ℕ) : ℝ) + (t : ℝ))

theorem p520_ray_not.{u1, v1} : ¬ (p520_ray.{u1, v1}).IsDeformationRetractInDisk := by
  intro h
  have := p520_compact _ h
  obtain ⟨B, hB⟩ := (isCompact_range (p520_F_cont.{u1, v1})).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have h1 : p520_F.{u1, v1} (Quotient.mk _ (Sum.inl (ULift.up n))) ≤ B := hB ⟨_, rfl⟩
  have h2 : p520_F.{u1, v1} (Quotient.mk _ (Sum.inl (ULift.up n))) = (n : ℝ) := rfl
  rw [h2] at h1
  exact absurd hn (not_lt.mpr h1)

theorem p520_not_inf.{u1, v1} : ¬ (∀ G : TopGraph.{u1, v1}, G.HasInfinitePart → G.IsTree →
    G.IsDeformationRetractInDisk) := by
  intro h
  refine p520_ray_not.{u1, v1} (h _ (Or.inl ?_) p520_ray_tree)
  exact Infinite.of_injective (fun n : ℕ => (ULift.up n : ULift.{u1} ℕ)) (fun a b hab => ULift.up_injective hab)

theorem p520_compact_fin.{u1, v1} (G : TopGraph.{u1, v1}) (h : G.HasFiniteParts) :
    CompactSpace G.Realization := by
  obtain ⟨⟨hV⟩, ⟨hE⟩⟩ := h
  let tV : TopologicalSpace G.Vertex := ⊥
  let tE : TopologicalSpace G.Edge := ⊥
  have dV : DiscreteTopology G.Vertex := ⟨rfl⟩
  have dE : DiscreteTopology G.Edge := ⟨rfl⟩
  have fV : Finite G.Vertex := Finite.of_fintype _
  have fE : Finite G.Edge := Finite.of_fintype _
  have hc : CompactSpace (G.Vertex ⊕ (G.Edge × TopGraph.Interval)) := inferInstance
  exact Function.Surjective.compactSpace (f := Quotient.mk G.glueSetoid)
    continuous_coinduced_rng (fun q => Quotient.exists_rep q)

theorem p520_of_retr.{u1, v1} (G : TopGraph.{u1, v1}) [CompactSpace G.Realization]
    (e : C(G.Realization, ClosedDisk)) (he : Function.Injective e) (r : C(ClosedDisk, G.Realization))
    (hr : r.comp e = ContinuousMap.id G.Realization) : G.IsDeformationRetractInDisk := by
  have hemb : Topology.IsEmbedding e := (e.continuous.isClosedEmbedding he).isEmbedding
  have hre : ∀ x, r (e x) = x :=
    fun x => congrArg (fun f : C(G.Realization, G.Realization) => f x) hr
  have hconv : ∀ (t : TopGraph.Interval) (x : ClosedDisk),
      (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 2)) +
        (t : ℝ) • ((e (r x) : ClosedDisk) : EuclideanSpace ℝ (Fin 2)) ∈ ClosedDisk := fun t x =>
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) x.2 (e (r x)).2 (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel 1 (t : ℝ))
  have hcont : Continuous (fun p : TopGraph.Interval × ClosedDisk =>
      (⟨(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 2)) +
        (p.1 : ℝ) • ((e (r p.2) : ClosedDisk) : EuclideanSpace ℝ (Fin 2)), hconv p.1 p.2⟩ : ClosedDisk)) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp ((e.continuous.comp r.continuous).comp continuous_snd)))
  refine ⟨e, hemb, r, hr, ⟨⟨⟨_, hcont⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    refine Subtype.ext ?_
    show (1 - (0 : ℝ)) • (x : EuclideanSpace ℝ (Fin 2)) +
        (0 : ℝ) • ((e (r x) : ClosedDisk) : EuclideanSpace ℝ (Fin 2)) = x
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · intro x
    refine Subtype.ext ?_
    show (1 - (1 : ℝ)) • (x : EuclideanSpace ℝ (Fin 2)) +
        (1 : ℝ) • ((e (r x) : ClosedDisk) : EuclideanSpace ℝ (Fin 2)) = (e (r x) : ClosedDisk)
    rw [sub_self, one_smul, zero_smul, zero_add]
  · intro t x
    refine Subtype.ext ?_
    show (1 - (t : ℝ)) • ((e x : ClosedDisk) : EuclideanSpace ℝ (Fin 2)) +
        (t : ℝ) • ((e (r (e x)) : ClosedDisk) : EuclideanSpace ℝ (Fin 2)) = (e x : ClosedDisk)
    rw [hre x, ← add_smul, sub_add_cancel, one_smul]

theorem p520_tietze.{u1, v1, w1} (G : TopGraph.{u1, v1}) [CompactSpace G.Realization]
    (e : C(G.Realization, ClosedDisk)) (he : Function.Injective e) (I : Type w1)
    (phi : C(G.Realization, I → ℝ)) (rho : C(I → ℝ, G.Realization))
    (h : rho.comp phi = ContinuousMap.id G.Realization) :
    ∃ r : C(ClosedDisk, G.Realization), r.comp e = ContinuousMap.id G.Realization := by
  have hce : Topology.IsClosedEmbedding e := e.continuous.isClosedEmbedding he
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension hce phi
  refine ⟨rho.comp F, ?_⟩
  have hF' : F.comp e = phi := hF
  rw [ContinuousMap.comp_assoc, hF', h]

theorem p520_finite_of.{u1, v1, w1} (G : TopGraph.{u1, v1}) (hf : G.HasFiniteParts)
    (e : C(G.Realization, ClosedDisk)) (he : Function.Injective e) (I : Type w1)
    (phi : C(G.Realization, I → ℝ)) (rho : C(I → ℝ, G.Realization))
    (h : rho.comp phi = ContinuousMap.id G.Realization) : G.IsDeformationRetractInDisk := by
  have hc : CompactSpace G.Realization := p520_compact_fin G hf
  obtain ⟨r, hr⟩ := p520_tietze G e he I phi rho h
  exact p520_of_retr G e he r hr

def p520_AR.{a} (X : Type a) [TopologicalSpace X] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (phi : C(X, I → ℝ)) (rho : C(I → ℝ, X)), ∀ x, rho (phi x) = x

def p520_sh (x x0 s : ℝ) : ℝ := x0 + max (x - x0 - s) 0 - max (x0 - x - s) 0

theorem p520_sh_zero (x x0 : ℝ) : p520_sh x x0 0 = x := by
  unfold p520_sh
  rcases le_total x x0 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem p520_sh_ge (x x0 s : ℝ) (h : |x - x0| ≤ s) : p520_sh x x0 s = x0 := by
  unfold p520_sh
  have h1 := abs_le.1 h
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

def p520_s {I : Type} (z : Option I → ℝ) : ℝ := max (z none) 0

def p520_d {I : Type} [Fintype I] (q0 : I → ℝ) (z : Option I → ℝ) : ℝ :=
  ∑ i, |z (some i) - q0 i|

def p520_Sh {I : Type} (q0 : I → ℝ) (z : Option I → ℝ) : I → ℝ :=
  fun i => p520_sh (z (some i)) (q0 i) (p520_s z)

theorem p520_s_cont {I : Type} : Continuous (p520_s (I := I)) :=
  (continuous_apply none).max continuous_const

theorem p520_d_cont {I : Type} [Fintype I] (q0 : I → ℝ) : Continuous (p520_d q0) :=
  continuous_finsetSum _ (fun i _ => ((continuous_apply (some i)).sub continuous_const).abs)

theorem p520_Sh_cont {I : Type} (q0 : I → ℝ) : Continuous (p520_Sh q0) :=
  continuous_pi (fun i => (continuous_const.add
    ((((continuous_apply (some i)).sub continuous_const).sub p520_s_cont).max continuous_const)).sub
    (((continuous_const.sub (continuous_apply (some i))).sub p520_s_cont).max continuous_const))

theorem p520_Sh_eq {I : Type} [Fintype I] (q0 : I → ℝ) (z : Option I → ℝ)
    (h : p520_d q0 z ≤ p520_s z) : p520_Sh q0 z = q0 := by
  funext i
  refine p520_sh_ge _ _ _ (le_trans ?_ h)
  exact Finset.single_le_sum (f := fun i => |z (some i) - q0 i|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)

theorem p520_AR_step.{a, b} (X : Type a) [TopologicalSpace X] (Y : Type b) [TopologicalSpace Y]
    (j : Y → X) (ar : TopGraph.Interval → X) (c : X → Y) (h : X → ℝ) (y0 : Y)
    (hj : Continuous j) (ha : Continuous ar) (hc : Continuous c) (hh : Continuous h)
    (h2 : ∀ y, c (j y) = y) (h3 : ∀ y, h (j y) = 0) (h4 : ∀ t, c (ar t) = y0)
    (h5 : ∀ t, h (ar t) = (t : ℝ)) (h6 : ar TopGraph.zeroI = j y0)
    (h7 : ∀ x, (∃ y, x = j y) ∨ (∃ t, x = ar t)) (hY : p520_AR Y) : p520_AR X := by
  obtain ⟨I, hI, phi, rho, hrp⟩ := hY
  have hphi : Continuous (fun x => fun o : Option I => Option.elim o (h x) (fun i => phi (c x) i)) := by
    refine continuous_pi (fun o => ?_)
    cases o with
    | none => exact hh
    | some i => exact (continuous_apply i).comp (phi.continuous.comp hc)
  have hrho : Continuous (fun z : Option I → ℝ => if p520_s z ≤ p520_d (phi y0) z then j (rho (p520_Sh (phi y0) z))
      else ar (Set.projIcc (0 : ℝ) 1 zero_le_one (p520_s z - p520_d (phi y0) z))) := by
    refine Continuous.if_le (hj.comp (rho.continuous.comp (p520_Sh_cont _)))
      (ha.comp (continuous_projIcc.comp (p520_s_cont.sub (p520_d_cont _)))) p520_s_cont (p520_d_cont _) ?_
    intro z hz
    rw [p520_Sh_eq _ _ (le_of_eq hz.symm), hrp, hz, sub_self, Set.projIcc_left]
    exact h6.symm
  refine ⟨Option I, inferInstance, ⟨_, hphi⟩, ⟨_, hrho⟩, ?_⟩
  intro x
  show (if p520_s (fun o : Option I => Option.elim o (h x) (fun i => phi (c x) i)) ≤
      p520_d (phi y0) (fun o : Option I => Option.elim o (h x) (fun i => phi (c x) i))
    then j (rho (p520_Sh (phi y0) (fun o : Option I => Option.elim o (h x) (fun i => phi (c x) i))))
    else ar (Set.projIcc (0 : ℝ) 1 zero_le_one (p520_s (fun o : Option I => Option.elim o (h x) (fun i => phi (c x) i)) -
      p520_d (phi y0) (fun o : Option I => Option.elim o (h x) (fun i => phi (c x) i))))) = x
  rcases h7 x with ⟨y, rfl⟩ | ⟨t, rfl⟩
  · have hs0 : p520_s (fun o : Option I => Option.elim o (h (j y)) (fun i => phi (c (j y)) i)) = 0 := by
      show max (h (j y)) 0 = 0
      rw [h3, max_self]
    have hd0 : 0 ≤ p520_d (phi y0) (fun o : Option I => Option.elim o (h (j y)) (fun i => phi (c (j y)) i)) :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    rw [if_pos (by rw [hs0]; exact hd0)]
    have hSh : p520_Sh (phi y0) (fun o : Option I => Option.elim o (h (j y)) (fun i => phi (c (j y)) i)) = phi y := by
      funext i
      show p520_sh (phi (c (j y)) i) (phi y0 i) (p520_s _) = phi y i
      rw [hs0, p520_sh_zero, h2]
    rw [hSh, hrp]
  · have hs0 : p520_s (fun o : Option I => Option.elim o (h (ar t)) (fun i => phi (c (ar t)) i)) = (t : ℝ) := by
      show max (h (ar t)) 0 = (t : ℝ)
      rw [h5, max_eq_left t.2.1]
    have hd0 : p520_d (phi y0) (fun o : Option I => Option.elim o (h (ar t)) (fun i => phi (c (ar t)) i)) = 0 := by
      show ∑ i, |phi (c (ar t)) i - phi y0 i| = 0
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [h4, sub_self, abs_zero]
    rw [hs0, hd0]
    by_cases ht : (t : ℝ) ≤ 0
    · rw [if_pos ht, p520_Sh_eq _ _ (by rw [hs0, hd0]; exact t.2.1), hrp, ← h6]
      refine congrArg ar (Subtype.ext ?_)
      exact (le_antisymm ht t.2.1).symm
    · rw [if_neg ht, sub_zero, Set.projIcc_of_mem zero_le_one t.2]

def p520_Sq (z : ℝ × ℝ) : Prop := 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1

noncomputable def p520_S1 (z : ℝ × ℝ) : ℝ × ℝ := ((z.1 + z.2) / 2, z.2 / 4)

noncomputable def p520_S2 (z : ℝ × ℝ) : ℝ × ℝ := (1 / 2 + z.1 / 4, 1 / 2 + (z.1 + z.2) / 4)

noncomputable def p520_Dg (t : ℝ) : ℝ × ℝ := (t / 2, t / 2)

def p520_PL.{a, b} (X : Type a) [TopologicalSpace X] (V : Type b) (m : V → X) : Prop :=
  ∃ (e : X → ℝ × ℝ) (A : V → ℝ × ℝ → ℝ × ℝ), Continuous e ∧ Function.Injective e ∧
    (∀ w, ∃ p u v : ℝ × ℝ, ∀ z, A w z = p + z.1 • u + z.2 • v) ∧
    (∀ w, Function.Injective (A w)) ∧ (∀ w, A w 0 = e (m w)) ∧
    (∀ w z x, p520_Sq z → A w z = e x → z = 0) ∧
    (∀ w w' z z', w ≠ w' → p520_Sq z → p520_Sq z' → A w z ≠ A w' z')

theorem p520_S1Sq (z : ℝ × ℝ) (h : p520_Sq z) : p520_Sq (p520_S1 z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [p520_S1] <;> linarith

theorem p520_S2Sq (z : ℝ × ℝ) (h : p520_Sq z) : p520_Sq (p520_S2 z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [p520_S2] <;> linarith

theorem p520_DgSq (t : TopGraph.Interval) : p520_Sq (p520_Dg (t : ℝ)) := by
  have h1 := t.2.1
  have h2 := t.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [p520_Dg] <;> linarith

theorem p520_S1inj : Function.Injective p520_S1 := by
  intro z z' h
  have h1 : (z.1 + z.2) / 2 = (z'.1 + z'.2) / 2 := congrArg Prod.fst h
  have h2 : z.2 / 4 = z'.2 / 4 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

theorem p520_S2inj : Function.Injective p520_S2 := by
  intro z z' h
  have h1 : 1 / 2 + z.1 / 4 = 1 / 2 + z'.1 / 4 := congrArg Prod.fst h
  have h2 : 1 / 2 + (z.1 + z.2) / 4 = 1 / 2 + (z'.1 + z'.2) / 4 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

theorem p520_Dginj (t s : ℝ) (h : p520_Dg t = p520_Dg s) : t = s := by
  have h1 : t / 2 = s / 2 := congrArg Prod.fst h
  linarith

theorem p520_Dg0 (t : ℝ) (h : p520_Dg t = 0) : t = 0 := by
  have h1 : t / 2 = 0 := congrArg Prod.fst h
  linarith

theorem p520_S1z (z : ℝ × ℝ) (h : p520_S1 z = 0) : z = 0 := by
  have h1 : (z.1 + z.2) / 2 = 0 := congrArg Prod.fst h
  have h2 : z.2 / 4 = 0 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · show z.1 = 0
    linarith
  · show z.2 = 0
    linarith

theorem p520_S2ne0 (z : ℝ × ℝ) (hz : p520_Sq z) : p520_S2 z ≠ 0 := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 : 1 / 2 + z.1 / 4 = 0 := congrArg Prod.fst h
  linarith

theorem p520_S1Dg (z : ℝ × ℝ) (t : ℝ) (hz : p520_Sq z) (h : p520_S1 z = p520_Dg t) : z = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 : (z.1 + z.2) / 2 = t / 2 := congrArg Prod.fst h
  have h6 : z.2 / 4 = t / 2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · show z.1 = 0
    linarith
  · show z.2 = 0
    linarith

theorem p520_S2Dg (z : ℝ × ℝ) (t : ℝ) (hz : p520_Sq z) (ht : t ≤ 1) (h : p520_S2 z = p520_Dg t) : z = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have h5 : 1 / 2 + z.1 / 4 = t / 2 := congrArg Prod.fst h
  have h6 : 1 / 2 + (z.1 + z.2) / 4 = t / 2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · show z.1 = 0
    linarith
  · show z.2 = 0
    linarith

theorem p520_S12 (z z' : ℝ × ℝ) (hz : p520_Sq z) (hz' : p520_Sq z') : p520_S2 z ≠ p520_S1 z' := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨h1', h2', h3', h4'⟩ := hz'
  have h6 : 1 / 2 + (z.1 + z.2) / 4 = z'.2 / 4 := congrArg Prod.snd h
  linarith

theorem p520_S2zero : p520_S2 0 = p520_Dg 1 := by
  refine Prod.ext ?_ ?_
  · show 1 / 2 + (0 : ℝ) / 4 = 1 / 2
    ring
  · show 1 / 2 + ((0 : ℝ) + 0) / 4 = 1 / 2
    ring

theorem p520_S1zero : p520_S1 0 = 0 := by
  refine Prod.ext ?_ ?_
  · show ((0 : ℝ) + 0) / 2 = 0
    ring
  · show (0 : ℝ) / 4 = 0
    ring

theorem p520_PL_step.{a, b, c1, d1} (X : Type a) [TopologicalSpace X] (Y : Type b) [TopologicalSpace Y]
    (V : Type c1) (V' : Type d1) (m : V → X) (m' : V' → Y) (io : V' → V) (pr : V → V') (v : V)
    (j : Y → X) (ar : TopGraph.Interval → X) (c : X → Y) (h : X → ℝ)
    (hc : Continuous c) (hh : Continuous h)
    (h2 : ∀ y, c (j y) = y) (h3 : ∀ y, h (j y) = 0) (h4 : ∀ t, c (ar t) = m' (pr v))
    (h5 : ∀ t, h (ar t) = (t : ℝ)) (h6 : ar TopGraph.zeroI = j (m' (pr v)))
    (h7 : ∀ x, (∃ y, x = j y) ∨ (∃ t, x = ar t))
    (g2 : ∀ x, x ≠ v → io (pr x) = x) (g3 : ∀ x', io x' ≠ v)
    (g4 : ∀ x', m (io x') = j (m' x')) (g5 : m v = ar TopGraph.oneI)
    (hY : p520_PL Y V' m') : p520_PL X V m := by
  obtain ⟨e, A, hec, hei, hA, hAi, hA0, hI3, hI4⟩ := hY
  obtain ⟨p0, u0, v0, hpuv⟩ := hA (pr v)
  have hp : e (m' (pr v)) = p0 := by
    rw [← hA0, hpuv]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
  have hEdef : ∃ E : X → ℝ × ℝ, Continuous E ∧ (∀ y, E (j y) = e y) ∧
      (∀ t : TopGraph.Interval, E (ar t) = A (pr v) (p520_Dg (t : ℝ))) := by
    refine ⟨fun x => e (c x) + (h x / 2) • (u0 + v0),
      (hec.comp hc).add ((hh.div_const 2).smul continuous_const), fun y => ?_, fun t => ?_⟩
    · show e (c (j y)) + (h (j y) / 2) • (u0 + v0) = e y
      rw [h2, h3, zero_div, zero_smul, add_zero]
    · show e (c (ar t)) + (h (ar t) / 2) • (u0 + v0) = A (pr v) (p520_Dg (t : ℝ))
      rw [h4, h5, hp, hpuv, smul_add, ← add_assoc]
      rfl
  obtain ⟨E, hEc, E1, E2⟩ := hEdef
  have hAn : ∃ An : V → ℝ × ℝ → ℝ × ℝ, (∀ z, An v z = A (pr v) (p520_S2 z)) ∧
      (∀ z, An (io (pr v)) z = A (pr v) (p520_S1 z)) ∧
      (∀ x, x ≠ v → x ≠ io (pr v) → ∀ z, An x z = A (pr x) z) := by
    classical
    refine ⟨fun x z => if x = v then A (pr v) (p520_S2 z) else
      if x = io (pr v) then A (pr v) (p520_S1 z) else A (pr x) z, fun z => ?_, fun z => ?_, fun x k1 k2 z => ?_⟩
    · dsimp only
      rw [if_pos rfl]
    · dsimp only
      rw [if_neg (g3 _), if_pos rfl]
    · dsimp only
      rw [if_neg k1, if_neg k2]
  obtain ⟨An, An1, An2, An3⟩ := hAn
  have tri : ∀ x, x = v ∨ x = io (pr v) ∨ (x ≠ v ∧ x ≠ io (pr v)) := by
    intro x
    by_cases k1 : x = v
    · exact Or.inl k1
    · by_cases k2 : x = io (pr v)
      · exact Or.inr (Or.inl k2)
      · exact Or.inr (Or.inr ⟨k1, k2⟩)
  have JA : ∀ (y : Y) (t : TopGraph.Interval), e y = A (pr v) (p520_Dg (t : ℝ)) → j y = ar t := by
    intro y t hyt
    have hz := hI3 (pr v) (p520_Dg (t : ℝ)) y (p520_DgSq t) hyt.symm
    have ht : t = TopGraph.zeroI := Subtype.ext (p520_Dg0 _ hz)
    have hey : e y = e (m' (pr v)) := by rw [hyt, hz, hA0]
    rw [hei hey, ht, h6]
  refine ⟨E, An, hEc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 x2 hx
    rcases h7 x1 with ⟨y1, rfl⟩ | ⟨t1, rfl⟩ <;> rcases h7 x2 with ⟨y2, rfl⟩ | ⟨t2, rfl⟩
    · rw [E1, E1] at hx
      rw [hei hx]
    · rw [E1, E2] at hx
      exact JA _ _ hx
    · rw [E2, E1] at hx
      exact (JA _ _ hx.symm).symm
    · rw [E2, E2] at hx
      exact congrArg ar (Subtype.ext (p520_Dginj _ _ (hAi _ hx)))
  · intro x
    rcases tri x with k | k | ⟨k1, k2⟩
    · refine ⟨p0 + (1 / 2 : ℝ) • u0 + (1 / 2 : ℝ) • v0, (1 / 4 : ℝ) • u0 + (1 / 4 : ℝ) • v0, (1 / 4 : ℝ) • v0,
        fun z => ?_⟩
      rw [k, An1, hpuv]
      simp only [p520_S2]
      module
    · refine ⟨p0, (1 / 2 : ℝ) • u0, (1 / 2 : ℝ) • u0 + (1 / 4 : ℝ) • v0, fun z => ?_⟩
      rw [k, An2, hpuv]
      simp only [p520_S1]
      module
    · obtain ⟨p, u, w, hw⟩ := hA (pr x)
      exact ⟨p, u, w, fun z => by rw [An3 x k1 k2, hw]⟩
  · intro x
    rcases tri x with k | k | ⟨k1, k2⟩
    · intro z z' hz
      rw [k, An1, An1] at hz
      exact p520_S2inj (hAi _ hz)
    · intro z z' hz
      rw [k, An2, An2] at hz
      exact p520_S1inj (hAi _ hz)
    · intro z z' hz
      rw [An3 x k1 k2, An3 x k1 k2] at hz
      exact hAi _ hz
  · intro x
    rcases tri x with k | k | ⟨k1, k2⟩
    · rw [k, An1, g5, E2, p520_S2zero]
      rfl
    · rw [k, An2, g4, E1, p520_S1zero, hA0]
    · rw [An3 x k1 k2, hA0, ← E1, ← g4, g2 x k1]
  · intro x z x1 hz hx
    rcases tri x with k | k | ⟨k1, k2⟩ <;> rcases h7 x1 with ⟨y, rfl⟩ | ⟨t, rfl⟩
    · rw [k, An1, E1] at hx
      exact absurd (hI3 _ _ _ (p520_S2Sq z hz) hx) (p520_S2ne0 z hz)
    · rw [k, An1, E2] at hx
      exact p520_S2Dg z _ hz t.2.2 (hAi _ hx)
    · rw [k, An2, E1] at hx
      exact p520_S1z z (hI3 _ _ _ (p520_S1Sq z hz) hx)
    · rw [k, An2, E2] at hx
      exact p520_S1Dg z _ hz (hAi _ hx)
    · rw [An3 x k1 k2, E1] at hx
      exact hI3 _ _ _ hz hx
    · rw [An3 x k1 k2, E2] at hx
      exact absurd hx (hI4 _ _ _ _ (fun hh => k2 ((g2 x k1).symm.trans (congrArg io hh))) hz (p520_DgSq t))
  · intro x x' z z' hne hz hz' heq
    rcases tri x with k | k | ⟨k1, k2⟩ <;> rcases tri x' with k' | k' | ⟨k1', k2'⟩
    · exact hne (k.trans k'.symm)
    · rw [k, k', An1, An2] at heq
      exact p520_S12 z z' hz hz' (hAi _ heq)
    · rw [k, An1, An3 x' k1' k2'] at heq
      exact hI4 _ _ _ _ (fun hh => k2' ((g2 x' k1').symm.trans (congrArg io hh.symm))) (p520_S2Sq z hz) hz' heq
    · rw [k, k', An2, An1] at heq
      exact p520_S12 z' z hz' hz (hAi _ heq.symm)
    · exact hne (k.trans k'.symm)
    · rw [k, An2, An3 x' k1' k2'] at heq
      exact hI4 _ _ _ _ (fun hh => k2' ((g2 x' k1').symm.trans (congrArg io hh.symm))) (p520_S1Sq z hz) hz' heq
    · rw [k', An3 x k1 k2, An1] at heq
      exact hI4 _ _ _ _ (fun hh => k2 ((g2 x k1).symm.trans (congrArg io hh))) hz (p520_S2Sq z' hz') heq
    · rw [k', An3 x k1 k2, An2] at heq
      exact hI4 _ _ _ _ (fun hh => k2 ((g2 x k1).symm.trans (congrArg io hh))) hz (p520_S1Sq z' hz') heq
    · rw [An3 x k1 k2, An3 x' k1' k2'] at heq
      exact hI4 _ _ _ _ (fun hh => hne (((g2 x k1).symm.trans (congrArg io hh)).trans (g2 x' k1'))) hz hz' heq

def p520_mk.{u1, v1} (G : TopGraph.{u1, v1}) (x : G.Vertex ⊕ (G.Edge × TopGraph.Interval)) : G.Realization :=
  Quotient.mk G.glueSetoid x

theorem p520_eqv_lift.{a, b} {α : Type a} {β : Type b} (r : α → α → Prop) (F : α → β)
    (h : ∀ x y, r x y → F x = F y) (x y : α) (hxy : Relation.EqvGen r x y) : F x = F y := by
  induction hxy with
  | rel x y h' => exact h x y h'
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem p520_edge_cont.{u1, v1} (G : TopGraph.{u1, v1}) (e : G.Edge) :
    Continuous (fun t : TopGraph.Interval => p520_mk G (Sum.inr (e, t))) := by
  let tV : TopologicalSpace G.Vertex := ⊥
  let tE : TopologicalSpace G.Edge := ⊥
  exact continuous_coinduced_rng.comp (continuous_inr.comp (Continuous.prodMk continuous_const continuous_id))

theorem p520_cont_lift.{u1, v1, a} (G : TopGraph.{u1, v1}) {Z : Type a} [TopologicalSpace Z]
    (F : G.Realization → Z)
    (h : ∀ e : G.Edge, Continuous (fun t : TopGraph.Interval => F (p520_mk G (Sum.inr (e, t))))) :
    Continuous F := by
  let tV : TopologicalSpace G.Vertex := ⊥
  let tE : TopologicalSpace G.Edge := ⊥
  have dV : DiscreteTopology G.Vertex := ⟨rfl⟩
  have dE : DiscreteTopology G.Edge := ⟨rfl⟩
  refine continuous_coinduced_dom.2 ?_
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact continuous_of_discreteTopology
  · exact continuous_prod_of_discrete_left.2 (fun e => h e)

abbrev p520_del.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) : TopGraph.{u1, v1} where
  Vertex := {x : G.Vertex // x ≠ v}
  Edge := {e : G.Edge // e ≠ e0}
  source := fun e => ⟨G.source e.1, (hl e.1 e.2).1⟩
  target := fun e => ⟨G.target e.1, (hl e.1 e.2).2⟩

noncomputable def p520_cc.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex) :
    G.Vertex ⊕ (G.Edge × TopGraph.Interval) → (p520_del G v e0 hl).Realization :=
  Sum.elim
    (fun a => @dite _ (a = v) (Classical.propDecidable _)
      (fun _ => p520_mk (p520_del G v e0 hl) (Sum.inl w))
      (fun k => p520_mk (p520_del G v e0 hl) (Sum.inl ⟨a, k⟩)))
    (fun p => @dite _ (p.1 = e0) (Classical.propDecidable _)
      (fun _ => p520_mk (p520_del G v e0 hl) (Sum.inl w))
      (fun k => p520_mk (p520_del G v e0 hl) (Sum.inr (⟨p.1, k⟩, p.2))))

theorem p520_cc_resp.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1))
    (x y : G.Vertex ⊕ (G.Edge × TopGraph.Interval)) (hxy : G.GlueStep x y) :
    p520_cc G v e0 hl w x = p520_cc G v e0 hl w y := by
  rcases hxy with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · unfold p520_cc
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases he : e = e0
    · rw [dif_pos he, he]
      rcases ho with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [dif_neg (by rw [k1]; exact w.2)]
        exact congrArg (fun a => p520_mk (p520_del G v e0 hl) (Sum.inl a)) (Subtype.ext k1)
      · rw [dif_pos k1]
    · rw [dif_neg (hl e he).1, dif_neg he]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨⟨e, he⟩, rfl, rfl⟩))
  · unfold p520_cc
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases he : e = e0
    · rw [dif_pos he, he]
      rcases ho with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [dif_pos k2]
      · rw [dif_neg (by rw [k2]; exact w.2)]
        exact congrArg (fun a => p520_mk (p520_del G v e0 hl) (Sum.inl a)) (Subtype.ext k2)
    · rw [dif_neg (hl e he).2, dif_neg he]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e, he⟩, rfl, rfl⟩))

noncomputable def p520_c.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    G.Realization → (p520_del G v e0 hl).Realization :=
  Quotient.lift (p520_cc G v e0 hl w)
    (fun x y hxy => p520_eqv_lift _ _ (p520_cc_resp G v e0 hl w ho) x y hxy)

noncomputable def p520_tr.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge) (t : ℝ) : ℝ :=
  @ite _ (G.target e0 = v) (Classical.propDecidable _) t (1 - t)

theorem p520_tr_mem.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge) (t : TopGraph.Interval) :
    p520_tr G v e0 (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  unfold p520_tr
  by_cases k : G.target e0 = v
  · rw [if_pos k]
    exact t.2
  · rw [if_neg k]
    exact ⟨sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩

theorem p520_tr_tr.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge) (t : ℝ) :
    p520_tr G v e0 (p520_tr G v e0 t) = t := by
  unfold p520_tr
  by_cases k : G.target e0 = v
  · rw [if_pos k, if_pos k]
  · rw [if_neg k, if_neg k, sub_sub_cancel]

theorem p520_tr_cont.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge) :
    Continuous (p520_tr G v e0) := by
  unfold p520_tr
  by_cases k : G.target e0 = v
  · simp only [if_pos k]
    exact continuous_id
  · simp only [if_neg k]
    exact continuous_const.sub continuous_id

noncomputable def p520_tau.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (t : TopGraph.Interval) : TopGraph.Interval := ⟨p520_tr G v e0 (t : ℝ), p520_tr_mem G v e0 t⟩

noncomputable def p520_hh.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge) :
    G.Vertex ⊕ (G.Edge × TopGraph.Interval) → ℝ :=
  Sum.elim (fun a => @ite _ (a = v) (Classical.propDecidable _) 1 0)
    (fun p => @ite _ (p.1 = e0) (Classical.propDecidable _) (p520_tr G v e0 (p.2 : ℝ)) 0)

theorem p520_hh_resp.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1))
    (x y : G.Vertex ⊕ (G.Edge × TopGraph.Interval)) (hxy : G.GlueStep x y) :
    p520_hh G v e0 x = p520_hh G v e0 y := by
  rcases hxy with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · unfold p520_hh p520_tr
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases he : e = e0
    · rw [if_pos he, he]
      rcases ho with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [if_neg (by rw [k1]; exact w.2), if_pos k2]
        rfl
      · rw [if_pos k1, if_neg (by rw [k2]; exact w.2)]
        exact (sub_zero (1 : ℝ)).symm
    · rw [if_neg (hl e he).1, if_neg he]
  · unfold p520_hh p520_tr
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases he : e = e0
    · rw [if_pos he, he]
      by_cases k : G.target e0 = v
      · rw [if_pos k, if_pos k]
        rfl
      · rw [if_neg k, if_neg k]
        exact (sub_self (1 : ℝ)).symm
    · rw [if_neg (hl e he).2, if_neg he]

noncomputable def p520_h.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    G.Realization → ℝ :=
  Quotient.lift (p520_hh G v e0)
    (fun x y hxy => p520_eqv_lift _ _ (p520_hh_resp G v e0 hl w ho) x y hxy)

noncomputable def p520_ar.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (t : TopGraph.Interval) : G.Realization :=
  p520_mk G (Sum.inr (e0, p520_tau G v e0 t))

theorem p520_jj_resp.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v)
    (x y : (p520_del G v e0 hl).Vertex ⊕ ((p520_del G v e0 hl).Edge × TopGraph.Interval))
    (hxy : (p520_del G v e0 hl).GlueStep x y) :
    p520_mk G (Sum.map Subtype.val (Prod.map Subtype.val id) x) =
      p520_mk G (Sum.map Subtype.val (Prod.map Subtype.val id) y) := by
  rcases hxy with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨e.1, rfl, rfl⟩))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨e.1, rfl, rfl⟩))

def p520_j.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) :
    (p520_del G v e0 hl).Realization → G.Realization :=
  Quotient.lift (fun x => p520_mk G (Sum.map Subtype.val (Prod.map Subtype.val id) x))
    (fun x y hxy => p520_eqv_lift _ _ (p520_jj_resp G v e0 hl) x y hxy)

theorem p520_j_cont.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) : Continuous (p520_j G v e0 hl) :=
  p520_cont_lift (p520_del G v e0 hl) (p520_j G v e0 hl) (fun e => p520_edge_cont G e.1)

theorem p520_ar_cont.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge) :
    Continuous (p520_ar G v e0) :=
  (p520_edge_cont G e0).comp
    (Continuous.subtype_mk ((p520_tr_cont G v e0).comp continuous_subtype_val) _)

theorem p520_c_cont.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    Continuous (p520_c G v e0 hl w ho) := by
  refine p520_cont_lift G _ (fun e => ?_)
  by_cases he : e = e0
  · have hk : (fun t : TopGraph.Interval => p520_c G v e0 hl w ho (p520_mk G (Sum.inr (e, t)))) =
        fun _ => p520_mk (p520_del G v e0 hl) (Sum.inl w) := by
      funext t
      show p520_cc G v e0 hl w (Sum.inr (e, t)) = _
      unfold p520_cc
      simp only [Sum.elim_inr]
      rw [dif_pos he]
    rw [hk]
    exact continuous_const
  · have hk : (fun t : TopGraph.Interval => p520_c G v e0 hl w ho (p520_mk G (Sum.inr (e, t)))) =
        fun t => p520_mk (p520_del G v e0 hl) (Sum.inr (⟨e, he⟩, t)) := by
      funext t
      show p520_cc G v e0 hl w (Sum.inr (e, t)) = _
      unfold p520_cc
      simp only [Sum.elim_inr]
      rw [dif_neg he]
    rw [hk]
    exact p520_edge_cont (p520_del G v e0 hl) ⟨e, he⟩

theorem p520_h_cont.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    Continuous (p520_h G v e0 hl w ho) := by
  refine p520_cont_lift G _ (fun e => ?_)
  by_cases he : e = e0
  · have hk : (fun t : TopGraph.Interval => p520_h G v e0 hl w ho (p520_mk G (Sum.inr (e, t)))) =
        fun t : TopGraph.Interval => p520_tr G v e0 (t : ℝ) := by
      funext t
      show p520_hh G v e0 (Sum.inr (e, t)) = _
      unfold p520_hh
      simp only [Sum.elim_inr]
      rw [if_pos he]
    rw [hk]
    exact (p520_tr_cont G v e0).comp continuous_subtype_val
  · have hk : (fun t : TopGraph.Interval => p520_h G v e0 hl w ho (p520_mk G (Sum.inr (e, t)))) =
        fun _ => (0 : ℝ) := by
      funext t
      show p520_hh G v e0 (Sum.inr (e, t)) = _
      unfold p520_hh
      simp only [Sum.elim_inr]
      rw [if_neg he]
    rw [hk]
    exact continuous_const

theorem p520_P2.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) (y : (p520_del G v e0 hl).Realization) :
    p520_c G v e0 hl w ho (p520_j G v e0 hl y) = y := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rcases x with a | ⟨e, t⟩
  · show p520_cc G v e0 hl w (Sum.inl a.1) = p520_mk _ (Sum.inl a)
    unfold p520_cc
    simp only [Sum.elim_inl]
    rw [dif_neg a.2]
  · show p520_cc G v e0 hl w (Sum.inr (e.1, t)) = p520_mk _ (Sum.inr (e, t))
    unfold p520_cc
    simp only [Sum.elim_inr]
    rw [dif_neg e.2]

theorem p520_P3.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) (y : (p520_del G v e0 hl).Realization) :
    p520_h G v e0 hl w ho (p520_j G v e0 hl y) = 0 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  rcases x with a | ⟨e, t⟩
  · show p520_hh G v e0 (Sum.inl a.1) = 0
    unfold p520_hh
    simp only [Sum.elim_inl]
    rw [if_neg a.2]
  · show p520_hh G v e0 (Sum.inr (e.1, t)) = 0
    unfold p520_hh
    simp only [Sum.elim_inr]
    rw [if_neg e.2]

theorem p520_P4.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) (t : TopGraph.Interval) :
    p520_c G v e0 hl w ho (p520_ar G v e0 t) = p520_mk (p520_del G v e0 hl) (Sum.inl w) := by
  show p520_cc G v e0 hl w (Sum.inr (e0, p520_tau G v e0 t)) = _
  unfold p520_cc
  simp only [Sum.elim_inr]
  rw [dif_pos trivial]

theorem p520_P5.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) (t : TopGraph.Interval) :
    p520_h G v e0 hl w ho (p520_ar G v e0 t) = (t : ℝ) := by
  show p520_hh G v e0 (Sum.inr (e0, p520_tau G v e0 t)) = (t : ℝ)
  unfold p520_hh
  simp only [Sum.elim_inr]
  rw [if_pos trivial]
  exact p520_tr_tr G v e0 (t : ℝ)

theorem p520_P6.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    p520_ar G v e0 TopGraph.zeroI = p520_j G v e0 hl (p520_mk (p520_del G v e0 hl) (Sum.inl w)) := by
  show p520_mk G (Sum.inr (e0, p520_tau G v e0 TopGraph.zeroI)) = p520_mk G (Sum.inl w.1)
  rcases ho with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have ht : p520_tau G v e0 TopGraph.zeroI = TopGraph.zeroI := by
      refine Subtype.ext ?_
      show p520_tr G v e0 0 = 0
      unfold p520_tr
      rw [if_pos k2]
    rw [ht]
    have hg : G.GlueStep (Sum.inl w.1) (Sum.inr (e0, TopGraph.zeroI)) := Or.inl ⟨e0, congrArg Sum.inl k1.symm, rfl⟩
    exact (Quotient.sound (Relation.EqvGen.rel _ _ hg)).symm
  · have ht : p520_tau G v e0 TopGraph.zeroI = TopGraph.oneI := by
      refine Subtype.ext ?_
      show p520_tr G v e0 0 = 1
      unfold p520_tr
      rw [if_neg (by rw [k2]; exact w.2), sub_zero]
    rw [ht]
    have hg : G.GlueStep (Sum.inl w.1) (Sum.inr (e0, TopGraph.oneI)) := Or.inr ⟨e0, congrArg Sum.inl k2.symm, rfl⟩
    exact (Quotient.sound (Relation.EqvGen.rel _ _ hg)).symm

theorem p520_P8.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    p520_mk G (Sum.inl v) = p520_ar G v e0 TopGraph.oneI := by
  show p520_mk G (Sum.inl v) = p520_mk G (Sum.inr (e0, p520_tau G v e0 TopGraph.oneI))
  rcases ho with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have ht : p520_tau G v e0 TopGraph.oneI = TopGraph.oneI := by
      refine Subtype.ext ?_
      show p520_tr G v e0 1 = 1
      unfold p520_tr
      rw [if_pos k2]
    rw [ht]
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨e0, congrArg Sum.inl k2.symm, rfl⟩))
  · have ht : p520_tau G v e0 TopGraph.oneI = TopGraph.zeroI := by
      refine Subtype.ext ?_
      show p520_tr G v e0 1 = 0
      unfold p520_tr
      rw [if_neg (by rw [k2]; exact w.2), sub_self]
    rw [ht]
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨e0, congrArg Sum.inl k1.symm, rfl⟩))

theorem p520_P7.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) (x : G.Realization) :
    (∃ y, x = p520_j G v e0 hl y) ∨ (∃ t, x = p520_ar G v e0 t) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  rcases x with a | ⟨e, t⟩
  · by_cases k : a = v
    · refine Or.inr ⟨TopGraph.oneI, ?_⟩
      show p520_mk G (Sum.inl a) = _
      rw [k]
      exact p520_P8 G v e0 hl w ho
    · exact Or.inl ⟨p520_mk (p520_del G v e0 hl) (Sum.inl ⟨a, k⟩), rfl⟩
  · by_cases k : e = e0
    · refine Or.inr ⟨p520_tau G v e0 t, ?_⟩
      show p520_mk G (Sum.inr (e, t)) = p520_mk G (Sum.inr (e0, p520_tau G v e0 (p520_tau G v e0 t)))
      rw [k, show p520_tau G v e0 (p520_tau G v e0 t) = t from Subtype.ext (p520_tr_tr G v e0 _)]
    · exact Or.inl ⟨p520_mk (p520_del G v e0 hl) (Sum.inr (⟨e, k⟩, t)), rfl⟩

theorem p520_graph_step.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1)) :
    (p520_AR (p520_del G v e0 hl).Realization → p520_AR G.Realization) ∧
    (p520_PL (p520_del G v e0 hl).Realization (p520_del G v e0 hl).Vertex
        (fun x => p520_mk (p520_del G v e0 hl) (Sum.inl x)) →
      p520_PL G.Realization G.Vertex (fun x => p520_mk G (Sum.inl x))) := by
  constructor
  · intro hY
    exact p520_AR_step G.Realization (p520_del G v e0 hl).Realization (p520_j G v e0 hl) (p520_ar G v e0)
      (p520_c G v e0 hl w ho) (p520_h G v e0 hl w ho) (p520_mk (p520_del G v e0 hl) (Sum.inl w))
      (p520_j_cont G v e0 hl) (p520_ar_cont G v e0) (p520_c_cont G v e0 hl w ho) (p520_h_cont G v e0 hl w ho)
      (p520_P2 G v e0 hl w ho) (p520_P3 G v e0 hl w ho) (p520_P4 G v e0 hl w ho) (p520_P5 G v e0 hl w ho)
      (p520_P6 G v e0 hl w ho) (p520_P7 G v e0 hl w ho) hY
  · intro hY
    refine p520_PL_step G.Realization (p520_del G v e0 hl).Realization G.Vertex (p520_del G v e0 hl).Vertex
      (fun x => p520_mk G (Sum.inl x)) (fun x => p520_mk (p520_del G v e0 hl) (Sum.inl x)) Subtype.val
      (fun x => @dite _ (x = v) (Classical.propDecidable _) (fun _ => w) (fun k => ⟨x, k⟩)) v
      (p520_j G v e0 hl) (p520_ar G v e0) (p520_c G v e0 hl w ho) (p520_h G v e0 hl w ho)
      (p520_c_cont G v e0 hl w ho) (p520_h_cont G v e0 hl w ho)
      (p520_P2 G v e0 hl w ho) (p520_P3 G v e0 hl w ho) ?_ (p520_P5 G v e0 hl w ho) ?_ (p520_P7 G v e0 hl w ho)
      ?_ (fun x => x.2) (fun x => rfl) (p520_P8 G v e0 hl w ho) hY
    · intro t
      dsimp only
      rw [dif_pos rfl]
      exact p520_P4 G v e0 hl w ho t
    · dsimp only
      rw [dif_pos rfl]
      exact p520_P6 G v e0 hl w ho
    · intro x k
      dsimp only
      rw [dif_neg k]

theorem p520_adjVE.{u1, v1} (G : TopGraph.{u1, v1}) (a : G.Vertex) (e : G.Edge) :
    G.incidenceGraph.Adj (Sum.inl a) (Sum.inr e) ↔ (a = G.source e ∨ a = G.target e) := by
  unfold TopGraph.incidenceGraph
  rw [SimpleGraph.fromRel_adj]
  simp only [TopGraph.incidenceAdj, ne_eq, reduceCtorEq, not_false_eq_true, true_and, or_self]

theorem p520_adjVV.{u1, v1} (G : TopGraph.{u1, v1}) (a b : G.Vertex) :
    ¬ G.incidenceGraph.Adj (Sum.inl a) (Sum.inl b) := by
  unfold TopGraph.incidenceGraph
  rw [SimpleGraph.fromRel_adj]
  simp only [TopGraph.incidenceAdj, or_self, and_false, not_false_eq_true]

theorem p520_adjEE.{u1, v1} (G : TopGraph.{u1, v1}) (a b : G.Edge) :
    ¬ G.incidenceGraph.Adj (Sum.inr a) (Sum.inr b) := by
  unfold TopGraph.incidenceGraph
  rw [SimpleGraph.fromRel_adj]
  simp only [TopGraph.incidenceAdj, or_self, and_false, not_false_eq_true]

theorem p520_leaf.{u1, v1} (G : TopGraph.{u1, v1}) (hf : G.HasFiniteParts) (ht : G.IsTree) (e1 : G.Edge) :
    ∃ (v : G.Vertex) (e0 : G.Edge), (v = G.source e0 ∨ v = G.target e0) ∧
      ∀ e, (v = G.source e ∨ v = G.target e) → e = e0 := by
  obtain ⟨⟨hV⟩, ⟨hE⟩⟩ := hf
  classical
  have hnt : Nontrivial (G.Vertex ⊕ G.Edge) := ⟨⟨Sum.inl (G.source e1), Sum.inr e1, Sum.inl_ne_inr⟩⟩
  obtain ⟨x, hx⟩ := ht.2.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hx
  obtain ⟨y, hy, huniq⟩ := hx
  rcases x with a | e
  · rcases y with b | e0
    · exact absurd hy (p520_adjVV G a b)
    · refine ⟨a, e0, (p520_adjVE G a e0).1 hy, fun e he => ?_⟩
      exact Sum.inr.inj (huniq (Sum.inr e) ((p520_adjVE G a e).2 he))
  · exfalso
    have h1 : G.incidenceGraph.Adj (Sum.inr e) (Sum.inl (G.source e)) :=
      ((p520_adjVE G _ e).2 (Or.inl rfl)).symm
    have h2 : G.incidenceGraph.Adj (Sum.inr e) (Sum.inl (G.target e)) :=
      ((p520_adjVE G _ e).2 (Or.inr rfl)).symm
    exact ht.1 e (Sum.inl.inj ((huniq _ h1).trans (huniq _ h2).symm))

noncomputable def p520_g.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex) :
    G.Vertex ⊕ G.Edge → (p520_del G v e0 hl).Vertex ⊕ (p520_del G v e0 hl).Edge :=
  Sum.elim
    (fun a => @dite _ (a = v) (Classical.propDecidable _) (fun _ => Sum.inl w) (fun k => Sum.inl ⟨a, k⟩))
    (fun e => @dite _ (e = e0) (Classical.propDecidable _) (fun _ => Sum.inl w) (fun k => Sum.inr ⟨e, k⟩))

theorem p520_g_adj.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1))
    (a : G.Vertex) (e : G.Edge) (h : a = G.source e ∨ a = G.target e) :
    p520_g G v e0 hl w (Sum.inl a) = p520_g G v e0 hl w (Sum.inr e) ∨
      (p520_del G v e0 hl).incidenceGraph.Adj (p520_g G v e0 hl w (Sum.inl a)) (p520_g G v e0 hl w (Sum.inr e)) := by
  unfold p520_g
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases he : e = e0
  · left
    rw [dif_pos he]
    rw [he] at h
    by_cases ka : a = v
    · rw [dif_pos ka]
    · rw [dif_neg ka]
      refine congrArg Sum.inl (Subtype.ext ?_)
      show a = w.1
      rcases ho with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases h with h | h
      · exact h.trans k1
      · exact absurd (h.trans k2) ka
      · exact absurd (h.trans k1) ka
      · exact h.trans k2
  · right
    have ka : a ≠ v := by
      rcases h with h | h
      · rw [h]
        exact (hl e he).1
      · rw [h]
        exact (hl e he).2
    rw [dif_neg ka, dif_neg he]
    exact (p520_adjVE (p520_del G v e0 hl) ⟨a, ka⟩ ⟨e, he⟩).2
      (h.imp (fun k => Subtype.ext k) (fun k => Subtype.ext k))

theorem p520_g_walk.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1))
    (x y : G.Vertex ⊕ G.Edge) (p : G.incidenceGraph.Walk x y) :
    (p520_del G v e0 hl).incidenceGraph.Reachable (p520_g G v e0 hl w x) (p520_g G v e0 hl w y) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih =>
    rename_i x0 z0 y0
    have hs : p520_g G v e0 hl w x0 = p520_g G v e0 hl w z0 ∨
        (p520_del G v e0 hl).incidenceGraph.Adj (p520_g G v e0 hl w x0) (p520_g G v e0 hl w z0) := by
      rcases x0 with a | e <;> rcases z0 with b | e'
      · exact absurd h (p520_adjVV G a b)
      · exact p520_g_adj G v e0 hl w ho a e' ((p520_adjVE G a e').1 h)
      · exact (p520_g_adj G v e0 hl w ho b e ((p520_adjVE G b e).1 h.symm)).imp Eq.symm SimpleGraph.Adj.symm
      · exact absurd h (p520_adjEE G e e')
    rcases hs with k | k
    · rw [k]
      exact ih
    · exact k.reachable.trans ih

theorem p520_del_tree.{u1, v1} (G : TopGraph.{u1, v1}) (v : G.Vertex) (e0 : G.Edge)
    (hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v) (w : (p520_del G v e0 hl).Vertex)
    (ho : (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1))
    (ht : G.IsTree) : (p520_del G v e0 hl).IsTree := by
  have hfadj : ∀ a b : (p520_del G v e0 hl).Vertex ⊕ (p520_del G v e0 hl).Edge,
      (p520_del G v e0 hl).incidenceGraph.Adj a b →
      G.incidenceGraph.Adj (Sum.map Subtype.val Subtype.val a) (Sum.map Subtype.val Subtype.val b) := by
    intro a b h
    rcases a with a | e <;> rcases b with b | e'
    · exact absurd h (p520_adjVV _ a b)
    · exact (p520_adjVE G a.1 e'.1).2 (((p520_adjVE _ a e').1 h).imp (congrArg Subtype.val) (congrArg Subtype.val))
    · exact ((p520_adjVE G b.1 e.1).2
        (((p520_adjVE _ b e).1 h.symm).imp (congrArg Subtype.val) (congrArg Subtype.val))).symm
    · exact absurd h (p520_adjEE _ e e')
  have hgf : ∀ x : (p520_del G v e0 hl).Vertex ⊕ (p520_del G v e0 hl).Edge,
      p520_g G v e0 hl w (Sum.map Subtype.val Subtype.val x) = x := by
    intro x
    rcases x with a | e
    · show p520_g G v e0 hl w (Sum.inl a.1) = Sum.inl a
      unfold p520_g
      simp only [Sum.elim_inl]
      rw [dif_neg a.2]
    · show p520_g G v e0 hl w (Sum.inr e.1) = Sum.inr e
      unfold p520_g
      simp only [Sum.elim_inr]
      rw [dif_neg e.2]
  refine ⟨fun e h => ht.1 e.1 (congrArg Subtype.val h), ?_, ?_⟩
  · have hne : Nonempty ((p520_del G v e0 hl).Vertex ⊕ (p520_del G v e0 hl).Edge) := ⟨Sum.inl w⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := ht.2.1.preconnected (Sum.map Subtype.val Subtype.val x) (Sum.map Subtype.val Subtype.val y)
    have hr := p520_g_walk G v e0 hl w ho _ _ p
    rw [hgf, hgf] at hr
    exact hr
  · exact SimpleGraph.IsAcyclic.comap (G := (p520_del G v e0 hl).incidenceGraph) (G' := G.incidenceGraph)
      ⟨Sum.map Subtype.val Subtype.val, fun {a b} h => hfadj a b h⟩
      (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩) ht.2.2

theorem p520_base.{u1, v1} (G : TopGraph.{u1, v1}) (ht : G.IsTree) (hE : IsEmpty G.Edge) :
    p520_AR G.Realization ∧ p520_PL G.Realization G.Vertex (fun x => p520_mk G (Sum.inl x)) := by
  have hwalk : ∀ x y : G.Vertex ⊕ G.Edge, G.incidenceGraph.Walk x y → x = y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons h p ih =>
      rename_i x0 z0 y0
      exfalso
      rcases x0 with a | e <;> rcases z0 with b | e'
      · exact p520_adjVV G a b h
      · exact hE.elim e'
      · exact hE.elim e
      · exact hE.elim e
  have hsubV : ∀ a b : G.Vertex, a = b := by
    intro a b
    obtain ⟨p⟩ := ht.2.1.preconnected (Sum.inl a) (Sum.inl b)
    exact Sum.inl.inj (hwalk _ _ p)
  obtain ⟨x0⟩ := ht.2.1.nonempty
  rcases x0 with v0 | e
  · have hsubX : ∀ x : G.Realization, x = p520_mk G (Sum.inl v0) := by
      intro x
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      rcases x with a | ⟨e, t⟩
      · show p520_mk G (Sum.inl a) = _
        rw [hsubV a v0]
      · exact hE.elim e
    refine ⟨⟨Empty, inferInstance, ⟨fun _ => fun _ => 0, continuous_const⟩,
      ⟨fun _ => p520_mk G (Sum.inl v0), continuous_const⟩, fun x => (hsubX x).symm⟩, ?_⟩
    refine ⟨fun _ => 0, fun _ z => z, continuous_const, fun x y _ => (hsubX x).trans (hsubX y).symm, ?_,
      fun w a b h => h, fun w => rfl, fun w z x _ h => h, fun w w' z z' hne _ _ => absurd (hsubV w w') hne⟩
    intro w
    refine ⟨0, ((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), fun z => ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_add, Prod.mk_add_mk, add_zero, Prod.mk.eta]
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_add, Prod.mk_add_mk, add_zero, Prod.mk.eta]
  · exact hE.elim e

theorem p520_all.{u1, v1} : ∀ (n : ℕ) (G : TopGraph.{u1, v1}), G.HasFiniteParts → G.IsTree →
    Nat.card G.Edge < n →
    p520_AR G.Realization ∧ p520_PL G.Realization G.Vertex (fun x => p520_mk G (Sum.inl x)) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro G hf ht hn
    by_cases hE : IsEmpty G.Edge
    · exact p520_base G ht hE
    · rw [not_isEmpty_iff] at hE
      obtain ⟨e1⟩ := hE
      obtain ⟨v, e0, hve, huniq⟩ := p520_leaf G hf ht e1
      have hl : ∀ e, e ≠ e0 → G.source e ≠ v ∧ G.target e ≠ v :=
        fun e he => ⟨fun k => he (huniq e (Or.inl k.symm)), fun k => he (huniq e (Or.inr k.symm))⟩
      have hw : ∃ w : (p520_del G v e0 hl).Vertex,
          (G.source e0 = w.1 ∧ G.target e0 = v) ∨ (G.source e0 = v ∧ G.target e0 = w.1) := by
        rcases hve with k | k
        · exact ⟨⟨G.target e0, fun h => ht.1 e0 (k.symm.trans h.symm)⟩, Or.inr ⟨k.symm, rfl⟩⟩
        · exact ⟨⟨G.source e0, fun h => ht.1 e0 (h.trans k)⟩, Or.inl ⟨rfl, k.symm⟩⟩
      obtain ⟨w, ho⟩ := hw
      have ht' := p520_del_tree G v e0 hl w ho ht
      obtain ⟨⟨hV⟩, ⟨hEd⟩⟩ := hf
      classical
      have hf' : (p520_del G v e0 hl).HasFiniteParts := ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩
      have hcard : Nat.card (p520_del G v e0 hl).Edge < n := by
        have h1 : Fintype.card {e : G.Edge // e ≠ e0} < Fintype.card G.Edge :=
          Fintype.card_subtype_lt (x := e0) (fun h => h rfl)
        rw [Nat.card_eq_fintype_card] at hn ⊢
        exact lt_of_lt_of_le h1 (Nat.lt_succ_iff.mp hn)
      obtain ⟨h1, h2⟩ := ih _ hf' ht' hcard
      exact ⟨(p520_graph_step G v e0 hl w ho).1 h1, (p520_graph_step G v e0 hl w ho).2 h2⟩

theorem p520_disk.{a} (X : Type a) [TopologicalSpace X] [CompactSpace X] (e : X → ℝ × ℝ)
    (hec : Continuous e) (hei : Function.Injective e) :
    ∃ D : C(X, ClosedDisk), Function.Injective D := by
  have hcf : Continuous (fun x => |(e x).1| + |(e x).2|) :=
    ((continuous_fst.comp hec).abs).add ((continuous_snd.comp hec).abs)
  obtain ⟨B, hB⟩ := (isCompact_range hcf).bddAbove
  have hb : ∀ x, |(e x).1| + |(e x).2| ≤ B := fun x => hB (Set.mem_range_self x)
  have hK : (0 : ℝ) < 2 * (max B 0 + 1) := by
    have := le_max_right B 0
    linarith
  have hBK : B ≤ max B 0 + 1 := by
    have := le_max_left B 0
    linarith
  have hmem : ∀ x, (WithLp.toLp 2 ![(e x).1 / (2 * (max B 0 + 1)), (e x).2 / (2 * (max B 0 + 1))] :
      EuclideanSpace ℝ (Fin 2)) ∈ ClosedDisk := by
    intro x
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    show √(‖(e x).1 / (2 * (max B 0 + 1))‖ ^ 2 + ‖(e x).2 / (2 * (max B 0 + 1))‖ ^ 2) ≤ 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h1 := hb x
    have h2 := abs_nonneg (e x).1
    have h3 := abs_nonneg (e x).2
    have ha : |(e x).1 / (2 * (max B 0 + 1))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
      linarith
    have hb' : |(e x).2 / (2 * (max B 0 + 1))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
      linarith
    have ha2 := abs_le.1 ha
    have hb2 := abs_le.1 hb'
    refine (Real.sqrt_le_sqrt (?_ : _ ≤ (1 : ℝ))).trans (le_of_eq Real.sqrt_one)
    nlinarith
  have hcont : Continuous (fun x => (⟨WithLp.toLp 2 ![(e x).1 / (2 * (max B 0 + 1)),
      (e x).2 / (2 * (max B 0 + 1))], hmem x⟩ : ClosedDisk)) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => ?_))) _
    fin_cases i
    · exact (continuous_fst.comp hec).div_const _
    · exact (continuous_snd.comp hec).div_const _
  refine ⟨⟨_, hcont⟩, ?_⟩
  intro x y h
  have h' : (WithLp.toLp 2 ![(e x).1 / (2 * (max B 0 + 1)), (e x).2 / (2 * (max B 0 + 1))] :
      EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![(e y).1 / (2 * (max B 0 + 1)), (e y).2 / (2 * (max B 0 + 1))] :=
    congrArg Subtype.val h
  have h0 : (e x).1 / (2 * (max B 0 + 1)) = (e y).1 / (2 * (max B 0 + 1)) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h'
  have h1 : (e x).2 / (2 * (max B 0 + 1)) = (e y).2 / (2 * (max B 0 + 1)) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h'
  rw [div_left_inj' (ne_of_gt hK)] at h0 h1
  exact hei (Prod.ext h0 h1)

theorem p520_fin.{u1, v1} (G : TopGraph.{u1, v1}) (hf : G.HasFiniteParts) (ht : G.IsTree) :
    G.IsDeformationRetractInDisk := by
  obtain ⟨⟨I, hI, phi, rho, hrp⟩, ⟨e, A, hec, hei, -⟩⟩ :=
    p520_all (Nat.card G.Edge + 1) G hf ht (Nat.lt_succ_self _)
  have hc : CompactSpace G.Realization := p520_compact_fin G hf
  obtain ⟨D, hD⟩ := p520_disk G.Realization e hec hei
  exact p520_finite_of G hf D hD I phi rho (ContinuousMap.ext hrp)

end Mo435107Corrected

open OMA.S_mo_435107 Mo435107Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_435107.main := by
  exact ⟨fun G hf ht => p520_fin G hf ht, p520_not_inf⟩
