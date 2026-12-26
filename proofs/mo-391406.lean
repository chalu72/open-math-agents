import OMAStatements.S_mo_391406

import Mathlib

/-!
# The codimension-matrix claim fails for abstract polytopes: a polytope with 17 faces

The polytope has a least face, two vertices, and above them the faces of the hemi-cube (the cube modulo the
antipodal map: 4 vertices, 6 edges, 3 squares) moved up by one rank: 4 edges, 6 two-dimensional faces, 3 facets,
and a greatest face; both vertices lie below every edge. It is encoded on a copy of `Fin 17`: face `i` is below
face `j` iff bit `j` of `p385_mask i` is set, and `p385_g` is the grade.

The order axioms, the bounds, the grading (`p385_g_lt`, `p385_g_mid`) and the diamond condition (`p385_dia_raw`)
are decided by the kernel. Strong connectedness: `p385_cert` (decided) says that in every section whose grades
differ by at least 3, each element of the open interval either has the least index there or is joined inside the
interval by at most two comparability steps to an element of smaller index; `p385_conn_aux` turns this into
paths by induction on the index.

The entry of A * B at (vertex, greatest face) is the sum over the faces H between them of
t^(g H - 1) * (-t)^(5 - g H) = t^4 * (1 - 4 + 6 - 3 + 1) = t^4, because the interval from a vertex to the
greatest face is a copy of the hemi-cube with its 1, 4, 6, 3, 1 faces. For R = ℤ and t = 1 the entry is 1, while
the identity matrix has 0 there (`p385_entry`, decided by the kernel).
-/

namespace Mo391406Corrected
open OMA.S_mo_391406

/-! ### The counterexample: a finite abstract polytope with 17 faces, encoded on `Fin 17`

Face `i` is below face `j` iff bit `j` of `p385_mask i` is set; `p385_g` is the grade. -/

/-- The carrier (a copy of `Fin 17`, so that the usual order of `Fin` is not in the way). -/
def p385_F : Type := Fin 17

instance p385_fintype : Fintype p385_F := inferInstanceAs (Fintype (Fin 17))

instance p385_decEq : DecidableEq p385_F := inferInstanceAs (DecidableEq (Fin 17))

/-- Row `i` of the order relation as a bit mask. -/
def p385_mask (i : Fin 17) : ℕ :=
  [131071, 98302, 94268, 90120, 86032, 77856, 77888, 86144, 90368, 94920, 95568, 96672, 69632, 73728, 81920, 131068, 65536].getD i.val 0

/-- The grade of face `i`. -/
def p385_g (i : Fin 17) : ℕ :=
  [0, 1, 2, 3, 3, 3, 3, 3, 3, 2, 2, 2, 4, 4, 4, 1, 5].getD i.val 0

/-- The order relation. -/
def p385_le (i j : Fin 17) : Bool := (p385_mask i).testBit j.val

/-- The strict order relation. -/
def p385_lt (i j : Fin 17) : Bool := p385_le i j && decide (i ≠ j)

theorem p385_refl : ∀ i : Fin 17, p385_le i i = true := by decide +kernel

theorem p385_antisymm : ∀ i j : Fin 17, p385_le i j = true → p385_le j i = true → i = j := by
  decide +kernel

theorem p385_trans : ∀ i j k : Fin 17,
    p385_le i j = true → p385_le j k = true → p385_le i k = true := by
  decide +kernel

theorem p385_le_top : ∀ i : Fin 17, p385_le i (16 : Fin 17) = true := by decide +kernel

theorem p385_bot_le : ∀ i : Fin 17, p385_le (0 : Fin 17) i = true := by decide +kernel

/-- The grade is strictly monotone. -/
theorem p385_g_lt : ∀ i j : Fin 17, p385_le i j = true → i ≠ j → p385_g i < p385_g j := by
  decide +kernel

/-- If the grades of `i < j` do not differ by one, some face lies strictly between. -/
theorem p385_g_mid : ∀ i j : Fin 17, p385_le i j = true → i ≠ j → p385_g i + 1 ≠ p385_g j →
    ∃ k : Fin 17, p385_lt i k = true ∧ p385_lt k j = true := by
  decide +kernel

/-- The diamond condition for the raw relation. -/
theorem p385_dia_raw : ∀ a b : Fin 17, p385_lt a b = true → p385_g b = p385_g a + 2 →
    ∃ c d : Fin 17, c ≠ d ∧
      ∀ e : Fin 17, (p385_lt a e = true ∧ p385_lt e b = true) ↔ (e = c ∨ e = d) := by
  decide +kernel

/-- Certificate of connectedness: in a section `[a, b]` whose grades differ by at least 3, every
element `x` of the open interval either has the least index among the elements of the open
interval, or is joined inside the open interval by at most two comparability steps to an element
of smaller index. -/
theorem p385_cert : ∀ a b x : Fin 17, p385_lt a x = true → p385_lt x b = true →
    p385_g a + 3 ≤ p385_g b →
    (∀ y : Fin 17, p385_lt a y = true → p385_lt y b = true → x.val ≤ y.val) ∨
    ∃ m m' : Fin 17, p385_lt a m = true ∧ p385_lt m b = true ∧ p385_lt a m' = true ∧
      p385_lt m' b = true ∧ (p385_le x m = true ∨ p385_le m x = true) ∧
      (p385_le m m' = true ∨ p385_le m' m = true) ∧ m'.val < x.val := by
  decide +kernel

instance p385_partialOrder : PartialOrder p385_F where
  le a b := p385_le a b = true
  le_refl := p385_refl
  le_trans := p385_trans
  le_antisymm := p385_antisymm

instance p385_decLE : DecidableLE p385_F :=
  fun a b => inferInstanceAs (Decidable (p385_le a b = true))

instance p385_boundedOrder : BoundedOrder p385_F where
  top := (16 : Fin 17)
  le_top := p385_le_top
  bot := (0 : Fin 17)
  bot_le := p385_bot_le

theorem p385_lt_raw (i j : Fin 17) : p385_lt i j = true ↔ (p385_le i j = true ∧ i ≠ j) := by
  unfold p385_lt
  rw [Bool.and_eq_true, decide_eq_true_eq]

theorem p385_lt_iff (a b : p385_F) : a < b ↔ p385_lt a b = true := by
  rw [lt_iff_le_and_ne]
  exact (p385_lt_raw a b).symm

instance p385_grade : GradeMinOrder ℕ p385_F where
  grade := p385_g
  grade_strictMono := fun a b h => by
    have hne : a ≠ b := ne_of_lt h
    exact p385_g_lt a b (le_of_lt h) hne
  covBy_grade := fun a b h => by
    rw [Nat.covBy_iff_add_one_eq]
    by_contra hne
    have hab : a ≠ b := ne_of_lt h.1
    obtain ⟨k, hk1, hk2⟩ := p385_g_mid a b (le_of_lt h.1) hab hne
    exact h.2 ((p385_lt_iff a k).mpr hk1) ((p385_lt_iff k b).mpr hk2)
  isMin_grade := fun a h => by
    have ha : a = ⊥ := isMin_iff_eq_bot.mp h
    subst ha
    exact isMin_iff_eq_bot.mpr rfl

/-- The reflexive transitive closure of a symmetric relation is symmetric. -/
theorem p385_rtg_symm {β : Type} (r : β → β → Prop) (hs : ∀ u v : β, r u v → r v u) {x y : β}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

/-- Every element of the open interval is joined to every element of smaller index. -/
theorem p385_conn_aux (a b : p385_F) (hab : p385_g a + 3 ≤ p385_g b) :
    ∀ n : ℕ, ∀ x y : Set.Ioo a b, Fin.val (x : p385_F) ≤ n →
      Fin.val (y : p385_F) < Fin.val (x : p385_F) →
      Relation.ReflTransGen (fun u v : Set.Ioo a b => (u : p385_F) ≤ v ∨ (v : p385_F) ≤ u) x y := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    omega
  | succ n ih =>
    intro x y hx hy
    rcases p385_cert a b x.1 ((p385_lt_iff _ _).mp x.2.1) ((p385_lt_iff _ _).mp x.2.2) hab with
      hmin | ⟨m, m', h1, h2, h3, h4, h5, h6, h7⟩
    · have h := hmin y.1 ((p385_lt_iff _ _).mp y.2.1) ((p385_lt_iff _ _).mp y.2.2)
      omega
    · obtain ⟨M, rfl⟩ : ∃ M : Set.Ioo a b, (M : p385_F) = m :=
        ⟨⟨m, (p385_lt_iff _ _).mpr h1, (p385_lt_iff _ _).mpr h2⟩, rfl⟩
      obtain ⟨M', rfl⟩ : ∃ M' : Set.Ioo a b, (M' : p385_F) = m' :=
        ⟨⟨m', (p385_lt_iff _ _).mpr h3, (p385_lt_iff _ _).mpr h4⟩, rfl⟩
      have s1 : Relation.ReflTransGen
          (fun u v : Set.Ioo a b => (u : p385_F) ≤ v ∨ (v : p385_F) ≤ u) x M :=
        Relation.ReflTransGen.single h5
      have s2 : Relation.ReflTransGen
          (fun u v : Set.Ioo a b => (u : p385_F) ≤ v ∨ (v : p385_F) ≤ u) M M' :=
        Relation.ReflTransGen.single h6
      have s3 : Relation.ReflTransGen
          (fun u v : Set.Ioo a b => (u : p385_F) ≤ v ∨ (v : p385_F) ≤ u) M' y := by
        rcases Nat.lt_trichotomy (Fin.val (M' : p385_F)) (Fin.val (y : p385_F)) with h | h | h
        · exact p385_rtg_symm _ (fun u v huv => Or.symm huv) (ih y M' (by omega) h)
        · have hy' : M' = y := Subtype.ext (Fin.ext h)
          rw [hy']
        · exact ih M' y (by omega) h
      exact s1.trans (s2.trans s3)

/-- (P3) holds. -/
theorem p385_sc : OMA.S_mo_391406.StronglyConnected p385_F := by
  intro a b hab x y
  rcases Nat.lt_trichotomy (Fin.val (x : p385_F)) (Fin.val (y : p385_F)) with h | h | h
  · exact p385_rtg_symm _ (fun u v huv => Or.symm huv) (p385_conn_aux a b hab _ y x le_rfl h)
  · have hxy : x = y := Subtype.ext (Fin.ext h)
    rw [hxy]
  · exact p385_conn_aux a b hab _ x y le_rfl h

/-- (P4) holds. -/
theorem p385_dia : OMA.S_mo_391406.Diamond p385_F := by
  intro a b hab hg
  obtain ⟨c, d, hcd, h⟩ := p385_dia_raw a b ((p385_lt_iff a b).mp hab) hg
  refine ⟨c, d, hcd, fun e => ?_⟩
  rw [p385_lt_iff, p385_lt_iff]
  exact h e

theorem p385_apex_ne : (1 : Fin 17) ≠ (0 : Fin 17) := by decide

theorem p385_top_ne : (16 : Fin 17) ≠ (0 : Fin 17) := by decide

/-- The entry of `A * B` at (face 1, greatest face) for `t = 1` over `ℤ` is not the entry of
the identity matrix (it is 1, not 0). -/
theorem p385_entry :
    (OMA.S_mo_391406.codimMatrix (1 : ℤ) p385_F * OMA.S_mo_391406.oddNegated (1 : ℤ) p385_F)
        ⟨(1 : Fin 17), p385_apex_ne⟩ ⟨(16 : Fin 17), p385_top_ne⟩ ≠
      (1 : Matrix (OMA.S_mo_391406.Face p385_F) (OMA.S_mo_391406.Face p385_F) ℤ)
        ⟨(1 : Fin 17), p385_apex_ne⟩ ⟨(16 : Fin 17), p385_top_ne⟩ := by
  decide +kernel

end Mo391406Corrected

open OMA.S_mo_391406 Mo391406Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391406.main) := by
  intro h
  have h1 := (h ℤ 1 p385_F p385_sc p385_dia).1
  exact p385_entry (by rw [h1])
