import OMAStatements.S_mo_121899

import Mathlib

/-!
# MathOverflow 121899 for a finite complex: a triangle and two edges in a tetrahedron

n = 3. S is the tetrahedron with vertices (-100,-50,0), (100,-50,0), (0,100,0), P = (0,0,30). Y consists of the triangle
A(-20,-20,0), B(20,-20,0), C(0,20,0) and of two edges U1(-30,1,0)-W1(2,1,10) and U2(30,-1,0)-W2(-2,-1,10), with all their
faces (13 faces). The three pieces are separated by linear functionals, so Y is a simplicial complex, and it lies in S.

Let X extend Y with underlying space S and no new vertices. X has finitely many faces, so the union of the hulls of the faces
with a vertex above the plane z = 0 is closed; it contains the points above the centroid G of ABC, hence G. So some face σ
of X has G in its hull and a vertex v with z > 0. By the intersection axiom σ contains A, B, C, so {A, B, C, v} is a face of
X, and v is W1, W2 or P. In each case an edge of Y passes through the interior of that tetrahedron (the points
(14/5,-1,17/2), (-46/25,1,44/5), (2/25,1,47/5)), which contradicts the intersection axiom.
-/

namespace Mo121899Changed
open OMA.S_mo_121899

noncomputable def ptA : Fin 3 → ℝ := ![-20, -20, 0]
noncomputable def ptB : Fin 3 → ℝ := ![20, -20, 0]
noncomputable def ptC : Fin 3 → ℝ := ![0, 20, 0]
noncomputable def ptU1 : Fin 3 → ℝ := ![-30, 1, 0]
noncomputable def ptW1 : Fin 3 → ℝ := ![2, 1, 10]
noncomputable def ptU2 : Fin 3 → ℝ := ![30, -1, 0]
noncomputable def ptW2 : Fin 3 → ℝ := ![-2, -1, 10]
noncomputable def ptP : Fin 3 → ℝ := ![0, 0, 30]

noncomputable def triT : Finset (Fin 3 → ℝ) := {ptA, ptB, ptC}
noncomputable def edge1 : Finset (Fin 3 → ℝ) := {ptU1, ptW1}
noncomputable def edge2 : Finset (Fin 3 → ℝ) := {ptU2, ptW2}
noncomputable def bigS : Finset (Fin 3 → ℝ) :=
  {![-100, -50, 0], ![100, -50, 0], ![0, 100, 0], ptP}

lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- A half-space containing the points contains their hull. -/
lemma half_space (a b c d : ℝ) {s : Set (Fin 3 → ℝ)}
    (h : ∀ p ∈ s, a * p 0 + b * p 1 + c * p 2 ≤ d) :
    ∀ p ∈ convexHull ℝ s, a * p 0 + b * p 1 + c * p 2 ≤ d := by
  have hc : Convex ℝ {p : Fin 3 → ℝ | a * p 0 + b * p 1 + c * p 2 ≤ d} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hx hu
    have h2 := mul_le_mul_of_nonneg_left hy hv
    have h3 : u * d + v * d = d := by rw [← add_mul, huv, one_mul]
    linarith
  intro p hp
  exact convexHull_min (t := {p : Fin 3 → ℝ | a * p 0 + b * p 1 + c * p 2 ≤ d}) h hc hp

/-- Explicit convex combinations of four points. -/
lemma mem_hull4 {s : Set (Fin 3 → ℝ)} {p q r t x : Fin 3 → ℝ}
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (ht : t ∈ s) (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a + b + c + d = 1)
    (hx : ∀ i, a * p i + b * q i + c * r i + d * t i = x i) : x ∈ convexHull ℝ s := by
  have h := (convex_convexHull ℝ s).sum_mem (t := Finset.univ) (w := ![a, b, c, d])
    (z := ![p, q, r, t])
    (by intro i _; fin_cases i <;> simpa)
    (by simpa [Fin.sum_univ_four] using h1)
    (by intro i _; fin_cases i <;> simp <;> apply subset_convexHull ℝ s <;> assumption)
  have e : (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℝ) i • (![p, q, r, t] : Fin 4 → Fin 3 → ℝ) i)
      = x := by
    funext i
    rw [← hx i]
    simp [Fin.sum_univ_four]
  rwa [e] at h

lemma mem_bigS (x y z : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ y + 50 * (1 - z / 30))
    (ha : 0 ≤ 1 - z / 30 - (y + 50 * (1 - z / 30)) / 150 - x / 100)
    (hb : 0 ≤ 1 - z / 30 - (y + 50 * (1 - z / 30)) / 150 + x / 100) :
    (![x, y, z] : Fin 3 → ℝ) ∈ convexHull ℝ (bigS : Set (Fin 3 → ℝ)) := by
  refine mem_hull4 (p := ![-100, -50, 0]) (q := ![100, -50, 0]) (r := ![0, 100, 0]) (t := ptP)
    (by simp [bigS]) (by simp [bigS]) (by simp [bigS]) (by simp [bigS])
    ((1 - z / 30 - (y + 50 * (1 - z / 30)) / 150 - x / 100) / 2)
    ((1 - z / 30 - (y + 50 * (1 - z / 30)) / 150 + x / 100) / 2)
    ((y + 50 * (1 - z / 30)) / 150) (z / 30)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring) ?_
  intro i
  fin_cases i <;> simp [ptP] <;> ring

lemma indep_T : AffineIndependent ℝ ((↑) : ↥(triT : Set (Fin 3 → ℝ)) → Fin 3 → ℝ) := by
  have h : AffineIndependent ℝ (![ptA, ptB, ptC] : Fin 3 → Fin 3 → ℝ) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h0
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h0
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    simp [Fin.sum_univ_three, ptA, ptB, ptC] at hw e0 e1
    intro i
    fin_cases i <;> simp <;> linarith
  have h2 := h.range
  have e : Set.range (![ptA, ptB, ptC] : Fin 3 → Fin 3 → ℝ) = (triT : Set (Fin 3 → ℝ)) := by
    ext x
    simp [triT]
    tauto
  rwa [e] at h2

lemma indep_S : AffineIndependent ℝ ((↑) : ↥(bigS : Set (Fin 3 → ℝ)) → Fin 3 → ℝ) := by
  have h : AffineIndependent ℝ
      (![![-100, -50, 0], ![100, -50, 0], ![0, 100, 0], ptP] : Fin 4 → Fin 3 → ℝ) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h0
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h0
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    have e2 := congrFun h0 2
    simp [Fin.sum_univ_four, ptP] at hw e0 e1 e2
    intro i
    fin_cases i <;> simp <;> linarith
  have h2 := h.range
  have e : Set.range (![![-100, -50, 0], ![100, -50, 0], ![0, 100, 0], ptP] : Fin 4 → Fin 3 → ℝ)
      = (bigS : Set (Fin 3 → ℝ)) := by
    ext x
    simp [bigS]
    tauto
  rwa [e] at h2

lemma indep_pair {p q : Fin 3 → ℝ} (h : p ≠ q) :
    AffineIndependent ℝ ((↑) : (({p, q} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) → Fin 3 → ℝ) := by
  have h2 := (affineIndependent_of_ne ℝ h).range
  have e : Set.range (![p, q] : Fin 2 → Fin 3 → ℝ)
      = (({p, q} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    ext x
    simp
    tauto
  rwa [e] at h2

lemma indep_1 : AffineIndependent ℝ ((↑) : ↥(edge1 : Set (Fin 3 → ℝ)) → Fin 3 → ℝ) := by
  refine indep_pair ?_
  intro h
  have := congrFun h 2
  norm_num [vec3_two, ptU1, ptW1] at this

lemma indep_2 : AffineIndependent ℝ ((↑) : ↥(edge2 : Set (Fin 3 → ℝ)) → Fin 3 → ℝ) := by
  refine indep_pair ?_
  intro h
  have := congrFun h 2
  norm_num [vec3_two, ptU2, ptW2] at this

lemma sep_T1 (x : Fin 3 → ℝ) (h : x ∈ convexHull ℝ (triT : Set (Fin 3 → ℝ)))
    (h' : x ∈ convexHull ℝ (edge1 : Set (Fin 3 → ℝ))) : False := by
  have h1 := half_space (-1) 0 3 20 (by
    intro p hp
    simp only [triT, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [vec3_two, ptA, ptB, ptC]) x h
  have h2 := half_space 1 0 (-3) (-28) (by
    intro p hp
    simp only [edge1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num [vec3_two, ptU1, ptW1]) x h'
  linarith

lemma sep_T2 (x : Fin 3 → ℝ) (h : x ∈ convexHull ℝ (triT : Set (Fin 3 → ℝ)))
    (h' : x ∈ convexHull ℝ (edge2 : Set (Fin 3 → ℝ))) : False := by
  have h1 := half_space 1 0 3 20 (by
    intro p hp
    simp only [triT, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [vec3_two, ptA, ptB, ptC]) x h
  have h2 := half_space (-1) 0 (-3) (-28) (by
    intro p hp
    simp only [edge2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num [vec3_two, ptU2, ptW2]) x h'
  linarith

lemma sep_12 (x : Fin 3 → ℝ) (h : x ∈ convexHull ℝ (edge1 : Set (Fin 3 → ℝ)))
    (h' : x ∈ convexHull ℝ (edge2 : Set (Fin 3 → ℝ))) : False := by
  have h1 := half_space 0 (-1) 0 (-1) (by
    intro p hp
    simp only [edge1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num [vec3_two, ptU1, ptW1]) x h
  have h2 := half_space 0 1 0 (-1) (by
    intro p hp
    simp only [edge2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num [vec3_two, ptU2, ptW2]) x h'
  linarith

/-- The triangle and the two edges, with all their faces. -/
noncomputable def cplxY : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) where
  faces := {s | s.Nonempty ∧ (s ⊆ triT ∨ s ⊆ edge1 ∨ s ⊆ edge2)}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, hs.2.imp hts.trans (Or.imp hts.trans hts.trans)⟩
  indep := by
    rintro s ⟨-, h | h | h⟩
    · exact indep_T.mono (Finset.coe_subset.2 h)
    · exact indep_1.mono (Finset.coe_subset.2 h)
    · exact indep_2.mono (Finset.coe_subset.2 h)
  inter_subset_convexHull := by
    rintro s t ⟨-, hs⟩ ⟨-, ht⟩ x ⟨hxs, hxt⟩
    have key : ∀ {a b : Finset (Fin 3 → ℝ)}, a ⊆ b → x ∈ convexHull ℝ (a : Set (Fin 3 → ℝ)) →
        x ∈ convexHull ℝ (b : Set (Fin 3 → ℝ)) :=
      fun h hx => convexHull_mono (Finset.coe_subset.2 h) hx
    rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht
    · exact (AffineIndependent.convexHull_inter (R := ℝ) indep_T hs ht).ge ⟨hxs, hxt⟩
    · exact (sep_T1 x (key hs hxs) (key ht hxt)).elim
    · exact (sep_T2 x (key hs hxs) (key ht hxt)).elim
    · exact (sep_T1 x (key ht hxt) (key hs hxs)).elim
    · exact (AffineIndependent.convexHull_inter (R := ℝ) indep_1 hs ht).ge ⟨hxs, hxt⟩
    · exact (sep_12 x (key hs hxs) (key ht hxt)).elim
    · exact (sep_T2 x (key ht hxt) (key hs hxs)).elim
    · exact (sep_12 x (key ht hxt) (key hs hxs)).elim
    · exact (AffineIndependent.convexHull_inter (R := ℝ) indep_2 hs ht).ge ⟨hxs, hxt⟩

lemma cplxY_finite : cplxY.faces.Finite := by
  refine (Finset.finite_toSet (triT.powerset ∪ (edge1.powerset ∪ edge2.powerset))).subset ?_
  rintro s ⟨-, h⟩
  simpa only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_powerset] using h

lemma sub_S : ∀ p, p ∈ triT ∨ p ∈ edge1 ∨ p ∈ edge2 →
    p ∈ convexHull ℝ (bigS : Set (Fin 3 → ℝ)) := by
  intro p hp
  simp only [triT, edge1, edge2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with (rfl | rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
    refine mem_bigS _ _ _ ?_ ?_ ?_ ?_ <;> norm_num

lemma cplxY_space : cplxY.space ⊆ convexHull ℝ (bigS : Set (Fin 3 → ℝ)) := by
  intro x hx
  obtain ⟨s, ⟨-, hs⟩, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  refine convexHull_min ?_ (convex_convexHull ℝ _) hxs
  intro p hp
  exact sub_S p (hs.imp (fun h => h hp) (Or.imp (fun h => h hp) (fun h => h hp)))

/-- An edge through the interior of the tetrahedron over the triangle excludes that tetrahedron. -/
lemma blocked (X : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (σ e : Finset (Fin 3 → ℝ))
    (hσ : σ ∈ X.faces) (he : e ∈ X.faces) (v q : Fin 3 → ℝ)
    (hT : triT ⊆ σ) (hv : v ∈ σ) (hd : ∀ p, p ∈ triT → p ∈ e → False) (hqv : q 2 ≠ v 2)
    (hqe : q ∈ convexHull ℝ (e : Set (Fin 3 → ℝ)))
    (hq : q ∈ convexHull ℝ ((insert v triT : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) : False := by
  have hf : insert v triT ∈ X.faces :=
    X.down_closed hσ (Finset.insert_subset hv hT) (Finset.insert_nonempty _ _)
  have h := X.inter_subset_convexHull hf he ⟨hq, hqe⟩
  have hs : (((insert v triT : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩ (e : Set (Fin 3 → ℝ)))
      ⊆ {v} := by
    rintro p ⟨hp, hpe⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hp) with h | h
    · exact h
    · exact (hd p h hpe).elim
  have h2 := convexHull_mono hs h
  rw [convexHull_singleton, Set.mem_singleton_iff] at h2
  exact hqv (by rw [h2])

lemma no_extension (X : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (hY : cplxY.faces ⊆ X.faces)
    (hsp : X.space = convexHull ℝ (bigS : Set (Fin 3 → ℝ)))
    (hvx : X.vertices ⊆ cplxY.vertices ∪ (bigS : Set (Fin 3 → ℝ))) : False := by
  have hTX : triT ∈ X.faces := hY ⟨⟨ptA, by simp [triT]⟩, Or.inl subset_rfl⟩
  have h1X : edge1 ∈ X.faces := hY ⟨⟨ptU1, by simp [edge1]⟩, Or.inr (Or.inl subset_rfl)⟩
  have h2X : edge2 ∈ X.faces := hY ⟨⟨ptU2, by simp [edge2]⟩, Or.inr (Or.inr subset_rfl)⟩
  -- the vertices of the faces of X
  have hvert : ∀ s ∈ X.faces, ∀ p ∈ s, p ∈ (triT ∪ (edge1 ∪ edge2)) ∪ bigS := by
    intro s hs p hp
    have hpX : p ∈ X.vertices :=
      X.down_closed hs (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)
    rcases hvx hpX with h | h
    · have h' := h.2
      simp only [Finset.singleton_subset_iff] at h'
      simp only [Finset.mem_union]
      exact Or.inl h'
    · exact Finset.mem_union_right _ h
  have hfin : X.faces.Finite := by
    refine (Finset.finite_toSet ((triT ∪ (edge1 ∪ edge2)) ∪ bigS).powerset).subset ?_
    intro s hs
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (hvert s hs))
  -- faces with a vertex above the bottom plane
  let F : Set (Finset (Fin 3 → ℝ)) := {s | s ∈ X.faces ∧ ∃ v ∈ s, 0 < v 2}
  have hF : F.Finite := hfin.subset (fun s hs => hs.1)
  have hK : IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set (Fin 3 → ℝ))) :=
    hF.isClosed_biUnion (fun s _ => (Finset.finite_toSet s).isClosed_convexHull ℝ)
  have hcont : Continuous (fun t : ℝ => (![0, -20 / 3, t] : Fin 3 → ℝ)) := by
    refine continuous_pi ?_
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (fun t : ℝ => (![0, -20 / 3, t] : Fin 3 → ℝ)) ⁻¹'
      (⋃ s ∈ F, convexHull ℝ (s : Set (Fin 3 → ℝ))) := by
    rintro t ⟨ht0, ht1⟩
    have hm : (![0, -20 / 3, t] : Fin 3 → ℝ) ∈ X.space := by
      rw [hsp]
      apply mem_bigS <;> linarith
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hm
    refine Set.mem_iUnion₂.2 ⟨s, ⟨hs, ?_⟩, hxs⟩
    by_contra hcon
    push Not at hcon
    have h := half_space 0 0 1 0 (by
      intro p hp
      have := hcon p hp
      linarith) _ hxs
    simp at h
    linarith
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    constructor <;> norm_num
  have hG := closure_minimal hsub (hK.preimage hcont) h0
  obtain ⟨σ, ⟨hσ, v, hvσ, hv0⟩, hGσ⟩ := Set.mem_iUnion₂.1 hG
  have hGT : (![0, -20 / 3, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (triT : Set (Fin 3 → ℝ)) := by
    refine mem_hull4 (p := ptA) (q := ptB) (r := ptC) (t := ptC)
      (by simp [triT]) (by simp [triT]) (by simp [triT]) (by simp [triT])
      (1 / 3) (1 / 3) (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    intro i
    fin_cases i <;> norm_num [vec3_two, ptA, ptB, ptC]
  have hI := X.inter_subset_convexHull hσ hTX ⟨hGσ, hGT⟩
  have hTσ : triT ⊆ σ := by
    intro p hp
    by_contra hpσ
    have hcases : ∀ r ∈ (σ : Set (Fin 3 → ℝ)) ∩ (triT : Set (Fin 3 → ℝ)),
        r ≠ p ∧ (r = ptA ∨ r = ptB ∨ r = ptC) := by
      rintro r ⟨hr, hrT⟩
      refine ⟨fun h => hpσ (h ▸ hr), ?_⟩
      simpa only [triT, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hrT
    simp only [triT, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · have h := half_space (-2) (-1) 0 (-20) (by
        intro r hr
        obtain ⟨hne, rfl | rfl | rfl⟩ := hcases r hr
        · exact (hne rfl).elim
        · norm_num [vec3_two, ptB]
        · norm_num [vec3_two, ptC]) _ hI
      norm_num at h
    · have h := half_space 2 (-1) 0 (-20) (by
        intro r hr
        obtain ⟨hne, rfl | rfl | rfl⟩ := hcases r hr
        · norm_num [vec3_two, ptA]
        · exact (hne rfl).elim
        · norm_num [vec3_two, ptC]) _ hI
      norm_num at h
    · have h := half_space 0 1 0 (-20) (by
        intro r hr
        obtain ⟨hne, rfl | rfl | rfl⟩ := hcases r hr
        · norm_num [vec3_two, ptA]
        · norm_num [vec3_two, ptB]
        · exact (hne rfl).elim) _ hI
      norm_num at h
  have hd1 : ∀ p, p ∈ triT → p ∈ edge1 → False := fun p h h' =>
    sep_T1 p (subset_convexHull ℝ _ h) (subset_convexHull ℝ _ h')
  have hd2 : ∀ p, p ∈ triT → p ∈ edge2 → False := fun p h h' =>
    sep_T2 p (subset_convexHull ℝ _ h) (subset_convexHull ℝ _ h')
  have hv3 : v = ptW1 ∨ v = ptW2 ∨ v = ptP := by
    have h := hvert σ hσ v hvσ
    simp only [triT, edge1, edge2, bigS, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with ((h | h | h) | (h | h) | (h | h)) | (h | h | h | h)
    · rw [h] at hv0; norm_num [vec3_two, ptA] at hv0
    · rw [h] at hv0; norm_num [vec3_two, ptB] at hv0
    · rw [h] at hv0; norm_num [vec3_two, ptC] at hv0
    · rw [h] at hv0; norm_num [vec3_two, ptU1] at hv0
    · exact Or.inl h
    · rw [h] at hv0; norm_num [vec3_two, ptU2] at hv0
    · exact Or.inr (Or.inl h)
    · rw [h] at hv0; norm_num [vec3_two] at hv0
    · rw [h] at hv0; norm_num [vec3_two] at hv0
    · rw [h] at hv0; norm_num [vec3_two] at hv0
    · exact Or.inr (Or.inr h)
  rcases hv3 with rfl | rfl | rfl
  · refine blocked X σ edge2 hσ h2X ptW1 ![14 / 5, -1, 17 / 2] hTσ hvσ hd2
      (by norm_num [vec3_two, ptW1]) ?_ ?_
    · refine mem_hull4 (p := ptU2) (q := ptW2) (r := ptW2) (t := ptW2)
        (by simp [edge2]) (by simp [edge2]) (by simp [edge2]) (by simp [edge2])
        (3 / 20) (17 / 20) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ?_
      intro i
      fin_cases i <;> norm_num [vec3_two, ptU2, ptW2]
    · refine mem_hull4 (p := ptA) (q := ptB) (r := ptC) (t := ptW1)
        (by simp [triT]) (by simp [triT]) (by simp [triT]) (by simp)
        (53 / 1600) (141 / 1600) (23 / 800) (17 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_
      intro i
      fin_cases i <;> norm_num [vec3_two, ptA, ptB, ptC, ptW1]
  · refine blocked X σ edge1 hσ h1X ptW2 ![-46 / 25, 1, 44 / 5] hTσ hvσ hd1
      (by norm_num [vec3_two, ptW2]) ?_ ?_
    · refine mem_hull4 (p := ptU1) (q := ptW1) (r := ptW1) (t := ptW1)
        (by simp [edge1]) (by simp [edge1]) (by simp [edge1]) (by simp [edge1])
        (3 / 25) (22 / 25) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ?_
      intro i
      fin_cases i <;> norm_num [vec3_two, ptU1, ptW1]
    · refine mem_hull4 (p := ptA) (q := ptB) (r := ptC) (t := ptW2)
        (by simp [triT]) (by simp [triT]) (by simp [triT]) (by simp)
        (17 / 2000) (9 / 2000) (107 / 1000) (22 / 25) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_
      intro i
      fin_cases i <;> norm_num [vec3_two, ptA, ptB, ptC, ptW2]
  · refine blocked X σ edge1 hσ h1X ptP ![2 / 25, 1, 47 / 5] hTσ hvσ hd1
      (by norm_num [vec3_two, ptP]) ?_ ?_
    · refine mem_hull4 (p := ptU1) (q := ptW1) (r := ptW1) (t := ptW1)
        (by simp [edge1]) (by simp [edge1]) (by simp [edge1]) (by simp [edge1])
        (3 / 50) (47 / 50) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ?_
      intro i
      fin_cases i <;> norm_num [vec3_two, ptU1, ptW1]
    · refine mem_hull4 (p := ptA) (q := ptB) (r := ptC) (t := ptP)
        (by simp [triT]) (by simp [triT]) (by simp [triT]) (by simp)
        (943 / 6000) (967 / 6000) (221 / 600) (47 / 150) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_
      intro i
      fin_cases i <;> norm_num [vec3_two, ptA, ptB, ptC, ptP]

end Mo121899Changed

open OMA.S_mo_121899 Mo121899Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121899.main) := by
  intro h
  obtain ⟨X, h1, h2, h3⟩ := h 3 cplxY bigS cplxY_finite indep_S cplxY_space
  exact no_extension X h1 h2 h3
