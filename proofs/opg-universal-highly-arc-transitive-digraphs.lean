import OMAStatements.S_opg_universal_highly_arc_transitive_digraphs

import Mathlib

/-!
# A universal, locally finite, highly arc transitive digraph without digons

The digraph is the example of DeVos, Mohar and Šámal (arXiv:1110.2945, Theorem 2.1). Let T be the 3-regular
tree with bipartition A ∪ B. The vertices are the edges of T, written as pairs (x, u) with x ∈ B, u ∈ A; there
is an arc (x, u) → (v, y) iff u and v are adjacent in T, x ≠ v and y ≠ u.
Model of T (`p337_T`): a root, and nodes given by one of three branches at the root followed by a list of
Boolean turns; B is the set of nodes of odd depth. Swapping two root branches and xor-ing a Boolean mask onto
the turns are automorphisms fixing the root, and one explicit reflection (`p337_iota`) moves the root.
- High arc transitivity: every vertex of T can be moved to the root, a non-backtracking walk from the root is
  a chain of children, and the coordinatewise maps are transitive on each depth; so automorphisms of T are
  transitive on non-backtracking walks of each length (`p337_path`). An s-arc of the digraph is a
  non-backtracking walk of T with 2s + 1 edges starting in B, and an automorphism of T that sends one vertex of
  B into B preserves B and induces an automorphism of the digraph.
- No loops and no digons: a closed non-backtracking walk of length 4 would give a vertex with two parents.
- Locally finite: in-degree and out-degree are 4.
- Universality: two vertices of the digraph are linked if they have a common out-neighbour; vertices sharing
  a vertex of T are joined by at most three links, T is connected, and a chain of links between the tails of two
  arcs gives an alternating walk containing both.
-/

namespace OpgUniversalHATCorrected
open OMA.S_opg_universal_highly_arc_transitive_digraphs

/-! ## M1: the 3-regular tree in relative coding -/

/-- The three branches at the root. -/
inductive p337_L : Type
  | x0 : p337_L
  | x1 : p337_L
  | x2 : p337_L
  deriving DecidableEq

/-- Vertices of the 3-regular tree: the root, or the vertex reached by branch `c` and then the
turns `l` (each turn chooses one of the two children). -/
inductive p337_T : Type
  | root : p337_T
  | node : p337_L → List Bool → p337_T

def p337_dep : p337_T → ℕ
  | p337_T.root => 0
  | p337_T.node _ l => l.length + 1

def p337_par (u : p337_T) : Bool := Nat.bodd (p337_dep u)

/-- `v` is a child of `u`. -/
def p337_ch (u v : p337_T) : Prop :=
  (u = p337_T.root ∧ ∃ c, v = p337_T.node c []) ∨
    ∃ c l d, u = p337_T.node c l ∧ v = p337_T.node c (l ++ [d])

def p337_TAdj (u v : p337_T) : Prop := p337_ch u v ∨ p337_ch v u

theorem p337_ch_dep {u v : p337_T} (h : p337_ch u v) : p337_dep v = p337_dep u + 1 := by
  rcases h with ⟨rfl, c, rfl⟩ | ⟨c, l, d, rfl, rfl⟩
  · rfl
  · show (l ++ [d]).length + 1 = l.length + 1 + 1
    rw [List.length_append]
    rfl

theorem p337_ch_unique {u u' v : p337_T} (h : p337_ch u v) (h' : p337_ch u' v) : u = u' := by
  rcases h with ⟨rfl, c, rfl⟩ | ⟨c, l, d, rfl, rfl⟩
  · rcases h' with ⟨rfl, _⟩ | ⟨c', l', d', rfl, h2⟩
    · rfl
    · exfalso
      injection h2 with h3 h4
      have h5 := congrArg List.length h4
      rw [List.length_append] at h5
      exact absurd h5 (Nat.succ_ne_zero _).symm
  · rcases h' with ⟨rfl, c', h2⟩ | ⟨c', l', d', rfl, h2⟩
    · exfalso
      injection h2 with h3 h4
      have h5 := congrArg List.length h4
      rw [List.length_append] at h5
      exact absurd h5 (Nat.succ_ne_zero _)
    · injection h2 with h3 h4
      have h5 := List.append_inj' h4 rfl
      rw [h3, h5.1]

theorem p337_tadj_symm {u v : p337_T} (h : p337_TAdj u v) : p337_TAdj v u := Or.symm h

theorem p337_tadj_par {u v : p337_T} (h : p337_TAdj u v) : p337_par v = !p337_par u := by
  rcases h with h | h
  · have h1 := p337_ch_dep h
    unfold p337_par
    rw [h1, Nat.bodd_succ]
  · have h1 := p337_ch_dep h
    unfold p337_par
    rw [h1, Nat.bodd_succ, Bool.not_not]

theorem p337_adj_root {w : p337_T} (h : p337_TAdj p337_T.root w) : ∃ c, w = p337_T.node c [] := by
  rcases h with h | h
  · rcases h with ⟨_, c, hc⟩ | ⟨c, l, d, h1, _⟩
    · exact ⟨c, hc⟩
    · exact p337_T.noConfusion h1
  · exfalso
    have h2 := p337_ch_dep h
    have h3 : p337_dep p337_T.root = 0 := rfl
    omega

/-! ## M2: automorphisms of the tree -/

def p337_IsAut (e : p337_T ≃ p337_T) : Prop :=
  (∀ u v, p337_TAdj u v → p337_TAdj (e u) (e v)) ∧
    ∀ u v, p337_TAdj u v → p337_TAdj (e.symm u) (e.symm v)

theorem p337_isAut_refl : p337_IsAut (Equiv.refl p337_T) :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem p337_isAut_symm {e : p337_T ≃ p337_T} (h : p337_IsAut e) : p337_IsAut e.symm :=
  ⟨h.2, h.1⟩

theorem p337_isAut_trans {e1 e2 : p337_T ≃ p337_T} (h1 : p337_IsAut e1) (h2 : p337_IsAut e2) :
    p337_IsAut (e1.trans e2) :=
  ⟨fun _ _ h => h2.1 _ _ (h1.1 _ _ h), fun _ _ h => h1.2 _ _ (h2.2 _ _ h)⟩

/-- The permutation given by an involution. -/
def p337_invE (f : p337_T → p337_T) (hf : ∀ u, f (f u) = u) : p337_T ≃ p337_T :=
  ⟨f, f, hf, hf⟩

theorem p337_invE_aut (f : p337_T → p337_T) (hf : ∀ u, f (f u) = u)
    (h : ∀ u v, p337_ch u v → p337_TAdj (f u) (f v)) : p337_IsAut (p337_invE f hf) := by
  have key : ∀ u v, p337_TAdj u v → p337_TAdj (f u) (f v) := by
    intro u v huv
    rcases huv with h1 | h1
    · exact h u v h1
    · exact p337_tadj_symm (h v u h1)
  exact ⟨key, key⟩

/-- Coordinatewise twist of a list of turns by a mask. -/
def p337_tw : List Bool → List Bool → List Bool
  | [], l => l
  | _ :: _, [] => []
  | m :: ms, d :: l => Bool.xor m d :: p337_tw ms l

theorem p337_tw_nil (m : List Bool) : p337_tw m [] = [] := by
  cases m <;> rfl

theorem p337_tw_tw (m l : List Bool) : p337_tw m (p337_tw m l) = l := by
  induction m generalizing l with
  | nil => rfl
  | cons a ms ih =>
    cases l with
    | nil => rfl
    | cons d l =>
      show Bool.xor a (Bool.xor a d) :: p337_tw ms (p337_tw ms l) = d :: l
      rw [ih]
      cases a <;> cases d <;> rfl

theorem p337_tw_append (m l : List Bool) (d : Bool) :
    ∃ d', p337_tw m (l ++ [d]) = p337_tw m l ++ [d'] := by
  induction m generalizing l with
  | nil => exact ⟨d, rfl⟩
  | cons a ms ih =>
    cases l with
    | nil =>
      refine ⟨Bool.xor a d, ?_⟩
      show Bool.xor a d :: p337_tw ms [] = [Bool.xor a d]
      rw [p337_tw_nil]
    | cons b l =>
      obtain ⟨d', hd'⟩ := ih l
      refine ⟨d', ?_⟩
      show Bool.xor a b :: p337_tw ms (l ++ [d]) = Bool.xor a b :: (p337_tw ms l ++ [d'])
      rw [hd']

theorem p337_tw_reach : ∀ (l l' : List Bool), l.length = l'.length → ∃ m, p337_tw m l = l'
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | d :: l, d' :: l', h => by
    obtain ⟨m, hm⟩ := p337_tw_reach l l' (Nat.succ.inj h)
    refine ⟨Bool.xor d d' :: m, ?_⟩
    show Bool.xor (Bool.xor d d') d :: p337_tw m l = d' :: l'
    rw [hm]
    cases d <;> cases d' <;> rfl

/-- Coordinatewise map: permute the branch at the root, twist the turns. -/
def p337_cw (π : p337_L → p337_L) (m : List Bool) : p337_T → p337_T
  | p337_T.root => p337_T.root
  | p337_T.node c l => p337_T.node (π c) (p337_tw m l)

theorem p337_cw_cw (π : p337_L → p337_L) (m : List Bool) (hπ : ∀ c, π (π c) = c) (u : p337_T) :
    p337_cw π m (p337_cw π m u) = u := by
  cases u with
  | root => rfl
  | node c l =>
    show p337_T.node (π (π c)) (p337_tw m (p337_tw m l)) = p337_T.node c l
    rw [hπ, p337_tw_tw]

theorem p337_cw_ch (π : p337_L → p337_L) (m : List Bool) {u v : p337_T} (h : p337_ch u v) :
    p337_ch (p337_cw π m u) (p337_cw π m v) := by
  rcases h with ⟨rfl, c, rfl⟩ | ⟨c, l, d, rfl, rfl⟩
  · refine Or.inl ⟨rfl, π c, ?_⟩
    show p337_T.node (π c) (p337_tw m []) = p337_T.node (π c) []
    rw [p337_tw_nil]
  · obtain ⟨d', hd'⟩ := p337_tw_append m l d
    refine Or.inr ⟨π c, p337_tw m l, d', rfl, ?_⟩
    show p337_T.node (π c) (p337_tw m (l ++ [d])) = p337_T.node (π c) (p337_tw m l ++ [d'])
    rw [hd']

def p337_cwE (c c' : p337_L) (m : List Bool) : p337_T ≃ p337_T :=
  p337_invE (p337_cw (fun x => Equiv.swap c c' x) m)
    (p337_cw_cw _ m (fun x => Equiv.swap_apply_self c c' x))

theorem p337_cwE_aut (c c' : p337_L) (m : List Bool) : p337_IsAut (p337_cwE c c' m) :=
  p337_invE_aut _ _ (fun _ _ h => Or.inl (p337_cw_ch _ m h))

theorem p337_cwE_ch (c c' : p337_L) (m : List Bool) {u v : p337_T} (h : p337_ch u v) :
    p337_ch (p337_cwE c c' m u) (p337_cwE c c' m v) :=
  p337_cw_ch _ m h

theorem p337_cwE_node (c c' : p337_L) (m l : List Bool) :
    p337_cwE c c' m (p337_T.node c l) = p337_T.node c' (p337_tw m l) := by
  show p337_T.node (Equiv.swap c c' c) (p337_tw m l) = p337_T.node c' (p337_tw m l)
  rw [Equiv.swap_apply_left]

/-- Reflection in the edge between the root and `node x0 []`. -/
def p337_iota : p337_T → p337_T
  | p337_T.root => p337_T.node p337_L.x0 []
  | p337_T.node p337_L.x0 [] => p337_T.root
  | p337_T.node p337_L.x0 (false :: l) => p337_T.node p337_L.x1 l
  | p337_T.node p337_L.x0 (true :: l) => p337_T.node p337_L.x2 l
  | p337_T.node p337_L.x1 l => p337_T.node p337_L.x0 (false :: l)
  | p337_T.node p337_L.x2 l => p337_T.node p337_L.x0 (true :: l)

theorem p337_iota_iota (u : p337_T) : p337_iota (p337_iota u) = u := by
  rcases u with _ | ⟨c, l⟩
  · rfl
  · cases c
    · rcases l with _ | ⟨d, l⟩
      · rfl
      · cases d <;> rfl
    · rfl
    · rfl

theorem p337_iota_adj {u v : p337_T} (h : p337_ch u v) :
    p337_TAdj (p337_iota u) (p337_iota v) := by
  rcases h with ⟨rfl, c, rfl⟩ | ⟨c, l, d, rfl, rfl⟩
  · cases c
    · exact Or.inr (Or.inl ⟨rfl, p337_L.x0, rfl⟩)
    · exact Or.inl (Or.inr ⟨p337_L.x0, [], false, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨p337_L.x0, [], true, rfl, rfl⟩)
  · cases c
    · rcases l with _ | ⟨b, l⟩
      · cases d
        · exact Or.inl (Or.inl ⟨rfl, p337_L.x1, rfl⟩)
        · exact Or.inl (Or.inl ⟨rfl, p337_L.x2, rfl⟩)
      · cases b
        · exact Or.inl (Or.inr ⟨p337_L.x1, l, d, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨p337_L.x2, l, d, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨p337_L.x0, false :: l, d, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨p337_L.x0, true :: l, d, rfl, rfl⟩)

def p337_iotaE : p337_T ≃ p337_T := p337_invE p337_iota p337_iota_iota

theorem p337_iotaE_aut : p337_IsAut p337_iotaE :=
  p337_invE_aut _ _ (fun _ _ h => p337_iota_adj h)

theorem p337_to_root_aux : ∀ (l : List Bool) (c : p337_L),
    ∃ e : p337_T ≃ p337_T, p337_IsAut e ∧ e (p337_T.node c l) = p337_T.root := by
  intro l
  induction l with
  | nil =>
    intro c
    refine ⟨(p337_cwE c p337_L.x0 []).trans p337_iotaE,
      p337_isAut_trans (p337_cwE_aut _ _ _) p337_iotaE_aut, ?_⟩
    show p337_iota (p337_cwE c p337_L.x0 [] (p337_T.node c [])) = p337_T.root
    rw [p337_cwE_node]
    rfl
  | cons d l ih =>
    intro c
    cases d
    · obtain ⟨e, he, he2⟩ := ih p337_L.x1
      refine ⟨(p337_cwE c p337_L.x0 []).trans (p337_iotaE.trans e),
        p337_isAut_trans (p337_cwE_aut _ _ _) (p337_isAut_trans p337_iotaE_aut he), ?_⟩
      show e (p337_iota (p337_cwE c p337_L.x0 [] (p337_T.node c (false :: l)))) = p337_T.root
      rw [p337_cwE_node]
      exact he2
    · obtain ⟨e, he, he2⟩ := ih p337_L.x2
      refine ⟨(p337_cwE c p337_L.x0 []).trans (p337_iotaE.trans e),
        p337_isAut_trans (p337_cwE_aut _ _ _) (p337_isAut_trans p337_iotaE_aut he), ?_⟩
      show e (p337_iota (p337_cwE c p337_L.x0 [] (p337_T.node c (true :: l)))) = p337_T.root
      rw [p337_cwE_node]
      exact he2

theorem p337_to_root (u : p337_T) :
    ∃ e : p337_T ≃ p337_T, p337_IsAut e ∧ e u = p337_T.root := by
  rcases u with _ | ⟨c, l⟩
  · exact ⟨Equiv.refl _, p337_isAut_refl, rfl⟩
  · exact p337_to_root_aux l c

theorem p337_conn (w : p337_T) : Relation.ReflTransGen p337_TAdj p337_T.root w := by
  rcases w with _ | ⟨c, l⟩
  · exact Relation.ReflTransGen.refl
  · induction l using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.single (Or.inl (Or.inl ⟨rfl, c, rfl⟩))
    | append_singleton l d ih =>
      exact Relation.ReflTransGen.tail ih (Or.inl (Or.inr ⟨c, l, d, rfl, rfl⟩))

theorem p337_rtg_symm {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem p337_conn2 (w w' : p337_T) : Relation.ReflTransGen p337_TAdj w w' :=
  Relation.ReflTransGen.trans
    (p337_rtg_symm (fun _ _ h => p337_tadj_symm h) (p337_conn w)) (p337_conn w')

theorem p337_par_pres {e : p337_T ≃ p337_T} (he : p337_IsAut e) {w0 : p337_T}
    (h0 : p337_par (e w0) = p337_par w0) (w : p337_T) : p337_par (e w) = p337_par w := by
  have h := p337_conn2 w0 w
  induction h with
  | refl => exact h0
  | tail _ hbc ih => rw [p337_tadj_par hbc, p337_tadj_par (he.1 _ _ hbc), ih]

theorem p337_three {α : Type} (a0 a1 a2 x x' : α) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2)
    (h12 : a1 ≠ a2) : (a0 ≠ x ∧ a0 ≠ x') ∨ (a1 ≠ x ∧ a1 ≠ x') ∨ (a2 ≠ x ∧ a2 ≠ x') := by
  by_contra hcon
  have c0 : a0 ≠ x → a0 = x' := fun h => by_contra (fun h' => hcon (Or.inl ⟨h, h'⟩))
  have c1 : a1 ≠ x → a1 = x' := fun h => by_contra (fun h' => hcon (Or.inr (Or.inl ⟨h, h'⟩)))
  have c2 : a2 ≠ x → a2 = x' := fun h => by_contra (fun h' => hcon (Or.inr (Or.inr ⟨h, h'⟩)))
  rcases eq_or_ne a0 x with h | h
  · have h1 : a1 = x' := c1 (fun h1 => h01 (h.trans h1.symm))
    have h2 : a2 = x' := c2 (fun h2 => h02 (h.trans h2.symm))
    exact h12 (h1.trans h2.symm)
  · have h0 : a0 = x' := c0 h
    rcases eq_or_ne a1 x with h1 | h1
    · have h2 : a2 = x' := c2 (fun h2 => h12 (h1.trans h2.symm))
      exact h02 (h0.trans h2.symm)
    · exact h01 (h0.trans (c1 h1).symm)

theorem p337_nb3 (u x x' : p337_T) : ∃ v, p337_TAdj u v ∧ v ≠ x ∧ v ≠ x' := by
  obtain ⟨e, he, heu⟩ := p337_to_root u
  have hn : ∀ c, p337_TAdj u (e.symm (p337_T.node c [])) := by
    intro c
    have h1 := he.2 _ _
      (show p337_TAdj p337_T.root (p337_T.node c []) from Or.inl (Or.inl ⟨rfl, c, rfl⟩))
    rwa [← heu, Equiv.symm_apply_apply] at h1
  have hinj : ∀ c c', c ≠ c' →
      e.symm (p337_T.node c []) ≠ e.symm (p337_T.node c' []) := by
    intro c c' hcc h
    exact hcc (p337_T.node.inj (e.symm.injective h)).1
  rcases p337_three (e.symm (p337_T.node p337_L.x0 [])) (e.symm (p337_T.node p337_L.x1 []))
      (e.symm (p337_T.node p337_L.x2 [])) x x'
      (hinj _ _ (fun h => p337_L.noConfusion h)) (hinj _ _ (fun h => p337_L.noConfusion h))
      (hinj _ _ (fun h => p337_L.noConfusion h)) with h | h | h
  · exact ⟨_, hn _, h.1, h.2⟩
  · exact ⟨_, hn _, h.1, h.2⟩
  · exact ⟨_, hn _, h.1, h.2⟩

theorem p337_nb_fin (u : p337_T) : {v | p337_TAdj u v}.Finite := by
  obtain ⟨e, he, heu⟩ := p337_to_root u
  have hfin : ({p337_T.node p337_L.x0 [], p337_T.node p337_L.x1 [],
      p337_T.node p337_L.x2 []} : Set p337_T).Finite := Set.toFinite _
  refine (hfin.image e.symm).subset ?_
  intro v hv
  have h1 : p337_TAdj p337_T.root (e v) := by
    rw [← heu]
    exact he.1 _ _ hv
  obtain ⟨c, hc⟩ := p337_adj_root h1
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  rw [hc]
  cases c
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-! ## M3: transitivity on non-backtracking walks -/

theorem p337_chain (p : ℕ → p337_T) (n : ℕ) (h0 : p 0 = p337_T.root)
    (hadj : ∀ k, k < n → p337_TAdj (p k) (p (k + 1)))
    (hnb : ∀ k, k + 2 ≤ n → p k ≠ p (k + 2)) : ∀ k, k < n → p337_ch (p k) (p (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rcases hadj 0 hk with h | h
    · exact h
    · exfalso
      have h2 := p337_ch_dep h
      rw [h0] at h2
      have h3 : p337_dep p337_T.root = 0 := rfl
      omega
  | succ k ih =>
    intro hk
    rcases hadj (k + 1) hk with h | h
    · exact h
    · exfalso
      exact hnb k (by omega) (p337_ch_unique (ih (by omega)) h)

theorem p337_chain_dep (p : ℕ → p337_T) (n : ℕ) (h0 : p 0 = p337_T.root)
    (hch : ∀ k, k < n → p337_ch (p k) (p (k + 1))) : ∀ k, k ≤ n → p337_dep (p k) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [h0]
    rfl
  | succ k ih =>
    intro hk
    rw [p337_ch_dep (hch k (by omega)), ih (by omega)]

theorem p337_rigid (p q : ℕ → p337_T) (n : ℕ) (hp0 : p 0 = p337_T.root)
    (hq0 : q 0 = p337_T.root) (hp : ∀ k, k < n → p337_ch (p k) (p (k + 1)))
    (hq : ∀ k, k < n → p337_ch (q k) (q (k + 1))) :
    ∃ e : p337_T ≃ p337_T, p337_IsAut e ∧ ∀ k, k ≤ n → e (p k) = q k := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨Equiv.refl _, p337_isAut_refl, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    rw [hk0]
    show p 0 = q 0
    rw [hp0, hq0]
  · have hdp := p337_chain_dep p n hp0 hp n le_rfl
    have hdq := p337_chain_dep q n hq0 hq n le_rfl
    have hr : p337_dep p337_T.root = 0 := rfl
    rcases hpn : p n with _ | ⟨c, l⟩
    · rw [hpn] at hdp
      omega
    rcases hqn : q n with _ | ⟨c', l'⟩
    · rw [hqn] at hdq
      omega
    rw [hpn] at hdp
    rw [hqn] at hdq
    have hlen : l.length = l'.length := by
      have h1 : p337_dep (p337_T.node c l) = l.length + 1 := rfl
      have h2 : p337_dep (p337_T.node c' l') = l'.length + 1 := rfl
      omega
    obtain ⟨m, hm⟩ := p337_tw_reach l l' hlen
    refine ⟨p337_cwE c c' m, p337_cwE_aut c c' m, ?_⟩
    have key : ∀ j k, k + j = n → p337_cwE c c' m (p k) = q k := by
      intro j
      induction j with
      | zero =>
        intro k hk
        have hkn : k = n := by omega
        rw [hkn, hpn, hqn, p337_cwE_node, hm]
      | succ j ih =>
        intro k hk
        have h1 := ih (k + 1) (by omega)
        have h2 := p337_cwE_ch c c' m (hp k (by omega))
        rw [h1] at h2
        exact p337_ch_unique h2 (hq k (by omega))
    intro k hk
    exact key (n - k) k (by omega)

theorem p337_path (n : ℕ) (p q : ℕ → p337_T)
    (hp : ∀ k, k < n → p337_TAdj (p k) (p (k + 1))) (hp2 : ∀ k, k + 2 ≤ n → p k ≠ p (k + 2))
    (hq : ∀ k, k < n → p337_TAdj (q k) (q (k + 1))) (hq2 : ∀ k, k + 2 ≤ n → q k ≠ q (k + 2)) :
    ∃ e : p337_T ≃ p337_T, p337_IsAut e ∧ ∀ k, k ≤ n → e (p k) = q k := by
  obtain ⟨fp, hfp, hfp0⟩ := p337_to_root (p 0)
  obtain ⟨fq, hfq, hfq0⟩ := p337_to_root (q 0)
  have cp := p337_chain (fun k => fp (p k)) n hfp0 (fun k hk => hfp.1 _ _ (hp k hk))
    (fun k hk h => hp2 k hk (fp.injective h))
  have cq := p337_chain (fun k => fq (q k)) n hfq0 (fun k hk => hfq.1 _ _ (hq k hk))
    (fun k hk h => hq2 k hk (fq.injective h))
  obtain ⟨e0, he0, he0k⟩ := p337_rigid (fun k => fp (p k)) (fun k => fq (q k)) n hfp0 hfq0 cp cq
  refine ⟨fp.trans (e0.trans fq.symm),
    p337_isAut_trans hfp (p337_isAut_trans he0 (p337_isAut_symm hfq)), ?_⟩
  intro k hk
  show fq.symm (e0 (fp (p k))) = q k
  rw [Equiv.symm_apply_eq]
  exact he0k k hk

/-! ## M4: the digraph on the chambers -/

/-- Chambers: edges of the tree, written as (end of odd depth, end of even depth). -/
def p337_V : Type := {e : p337_T × p337_T // p337_par e.1 = true ∧ p337_TAdj e.1 e.2}

def p337_D : Digraph p337_V :=
  ⟨fun e f => p337_TAdj e.1.2 f.1.1 ∧ e.1.1 ≠ f.1.1 ∧ f.1.2 ≠ e.1.2⟩

theorem p337_adj_iff {e f : p337_V} :
    p337_D.Adj e f ↔ (p337_TAdj e.1.2 f.1.1 ∧ e.1.1 ≠ f.1.1 ∧ f.1.2 ≠ e.1.2) := Iff.rfl

theorem p337_no4 {x u v y : p337_T} (h1 : p337_TAdj x u) (h2 : p337_TAdj u v)
    (h3 : p337_TAdj v y) (h4 : p337_TAdj y x) (hxv : x ≠ v) (hyu : y ≠ u) : False := by
  rcases h1 with a | a <;> rcases h2 with b | b <;> rcases h3 with c | c <;>
    rcases h4 with d | d <;>
  first
    | exact hxv (p337_ch_unique a b)
    | exact hxv (p337_ch_unique d c)
    | exact hyu (p337_ch_unique d a)
    | exact hyu (p337_ch_unique c b)
    | (have ha := p337_ch_dep a
       have hb := p337_ch_dep b
       have hc := p337_ch_dep c
       have hd := p337_ch_dep d
       omega)

theorem p337_D_irrefl (v : p337_V) : ¬ p337_D.Adj v v :=
  fun h => (p337_adj_iff.1 h).2.1 rfl

theorem p337_D_nodigon (a b : p337_V) (h : p337_D.Adj a b) : ¬ p337_D.Adj b a :=
  fun h' => p337_no4 a.2.2 (p337_adj_iff.1 h).1 b.2.2 (p337_adj_iff.1 h').1
    (p337_adj_iff.1 h).2.1 (p337_adj_iff.1 h).2.2

/-- The base chamber. -/
def p337_e0 : p337_V :=
  ⟨(p337_T.node p337_L.x0 [], p337_T.root), rfl, Or.inr (Or.inl ⟨rfl, p337_L.x0, rfl⟩)⟩

theorem p337_D_edge : ∃ a b : p337_V, p337_D.Adj a b :=
  ⟨p337_e0,
    ⟨(p337_T.node p337_L.x1 [], p337_T.node p337_L.x1 [false]), rfl,
      Or.inl (Or.inr ⟨p337_L.x1, [], false, rfl, rfl⟩)⟩,
    p337_adj_iff.2 ⟨Or.inl (Or.inl ⟨rfl, p337_L.x1, rfl⟩),
      fun h => p337_L.noConfusion (p337_T.node.inj h).1, fun h => p337_T.noConfusion h⟩⟩

theorem p337_pairs_fin (u : p337_T) :
    {q : p337_T × p337_T | p337_TAdj u q.1 ∧ p337_TAdj q.1 q.2}.Finite := by
  have h := Set.Finite.biUnion (p337_nb_fin u)
    (fun v _ => (p337_nb_fin v).image (fun y => (v, y)))
  refine h.subset ?_
  rintro ⟨v, y⟩ ⟨h1, h2⟩
  exact Set.mem_biUnion h1 ⟨y, h2, rfl⟩

theorem p337_locfin (v : p337_V) :
    {w | p337_D.Adj v w}.Finite ∧ {w | p337_D.Adj w v}.Finite := by
  constructor
  · have h := Set.Finite.preimage (f := fun w : p337_V => w.1)
      (Function.Injective.injOn Subtype.val_injective) (p337_pairs_fin v.1.2)
    refine h.subset ?_
    intro w hw
    exact ⟨(p337_adj_iff.1 hw).1, w.2.2⟩
  · have hinj : Function.Injective (fun w : p337_V => (w.1.2, w.1.1)) := by
      intro a b hab
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Prod.snd hab
      · exact congrArg Prod.fst hab
    have h := Set.Finite.preimage (f := fun w : p337_V => (w.1.2, w.1.1))
      (Function.Injective.injOn hinj) (p337_pairs_fin v.1.1)
    refine h.subset ?_
    intro w hw
    exact ⟨p337_tadj_symm (p337_adj_iff.1 hw).1, p337_tadj_symm w.2.2⟩

theorem p337_ind {e : p337_T ≃ p337_T} (he : p337_IsAut e)
    (hpar : ∀ w, p337_par (e w) = p337_par w) :
    ∃ σ : p337_V ≃ p337_V, (∀ a b, p337_D.Adj (σ a) (σ b) ↔ p337_D.Adj a b) ∧
      ∀ a, (σ a).1 = (e a.1.1, e a.1.2) := by
  have hpar' : ∀ w, p337_par (e.symm w) = p337_par w := by
    intro w
    have h := hpar (e.symm w)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨⟨fun a => ⟨(e a.1.1, e a.1.2), (hpar _).trans a.2.1, he.1 _ _ a.2.2⟩,
    fun a => ⟨(e.symm a.1.1, e.symm a.1.2), (hpar' _).trans a.2.1, he.2 _ _ a.2.2⟩,
    ?_, ?_⟩, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Prod.ext
    · exact e.symm_apply_apply a.1.1
    · exact e.symm_apply_apply a.1.2
  · intro a
    apply Subtype.ext
    apply Prod.ext
    · exact e.apply_symm_apply a.1.1
    · exact e.apply_symm_apply a.1.2
  · intro a b
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := p337_adj_iff.1 h
      have h1' : p337_TAdj (e a.1.2) (e b.1.1) := h1
      have h4 := he.2 _ _ h1'
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h4
      exact p337_adj_iff.2 ⟨h4, fun hh => h2 (congrArg e hh), fun hh => h3 (congrArg e hh)⟩
    · intro h
      obtain ⟨h1, h2, h3⟩ := p337_adj_iff.1 h
      exact p337_adj_iff.2 ⟨he.1 _ _ h1, fun hh => h2 (e.injective hh),
        fun hh => h3 (e.injective hh)⟩
  · intro a
    rfl

/-- The walk of the tree under an `s`-arc: `p (2 i) = (x i).1`, `p (2 i + 1) = (x i).2`. -/
theorem p337_walk (s : ℕ) (x : Fin (s + 1) → p337_V)
    (hx : OMA.S_opg_universal_highly_arc_transitive_digraphs.IsSArc p337_D x) :
    ∃ p : ℕ → p337_T, (∀ k, k < 2 * s + 1 → p337_TAdj (p k) (p (k + 1))) ∧
      (∀ k, k + 2 ≤ 2 * s + 1 → p k ≠ p (k + 2)) ∧
      ∀ i : Fin (s + 1), p (2 * i.val) = (x i).1.1 ∧ p (2 * i.val + 1) = (x i).1.2 := by
  let X : ℕ → p337_V := fun i => x ⟨min i s, Nat.lt_succ_of_le (Nat.min_le_right i s)⟩
  have hX : ∀ i (hi : i < s + 1), X i = x ⟨i, hi⟩ := by
    intro i hi
    show x ⟨min i s, _⟩ = x ⟨i, hi⟩
    congr 1
    apply Fin.ext
    show min i s = i
    omega
  have hA : ∀ i, i < s → p337_D.Adj (X i) (X (i + 1)) := by
    intro i hi
    rw [hX i (by omega), hX (i + 1) (by omega)]
    exact hx.1 ⟨i, hi⟩
  let p : ℕ → p337_T := fun k => if k % 2 = 0 then (X (k / 2)).1.1 else (X (k / 2)).1.2
  have pe : ∀ i, p (2 * i) = (X i).1.1 := by
    intro i
    show (if (2 * i) % 2 = 0 then (X ((2 * i) / 2)).1.1 else (X ((2 * i) / 2)).1.2) = _
    rw [if_pos (by omega), show (2 * i) / 2 = i by omega]
  have po : ∀ i, p (2 * i + 1) = (X i).1.2 := by
    intro i
    show (if (2 * i + 1) % 2 = 0 then (X ((2 * i + 1) / 2)).1.1
      else (X ((2 * i + 1) / 2)).1.2) = _
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
    rcases hi with rfl | rfl
    · rw [pe, po]
      exact (X i).2.2
    · rw [po, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pe]
      exact (p337_adj_iff.1 (hA i (by omega))).1
  · intro k hk
    obtain ⟨i, hi⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
    rcases hi with rfl | rfl
    · rw [pe, show 2 * i + 2 = 2 * (i + 1) by ring, pe]
      exact (p337_adj_iff.1 (hA i (by omega))).2.1
    · rw [po, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, po]
      exact fun h => (p337_adj_iff.1 (hA i (by omega))).2.2 h.symm
  · intro i
    rw [pe, po, hX i.val i.isLt]
    exact ⟨rfl, rfl⟩

theorem p337_hat :
    OMA.S_opg_universal_highly_arc_transitive_digraphs.IsHighlyArcTransitive p337_D := by
  intro s x y hx hy
  obtain ⟨p, hp1, hp2, hp3⟩ := p337_walk s x hx
  obtain ⟨q, hq1, hq2, hq3⟩ := p337_walk s y hy
  obtain ⟨e, he, hek⟩ := p337_path (2 * s + 1) p q hp1 hp2 hq1 hq2
  have h0 : p337_par (e (p 0)) = p337_par (p 0) := by
    rw [hek 0 (by omega)]
    have a' : p 0 = (x 0).1.1 := (hp3 0).1
    have b' : q 0 = (y 0).1.1 := (hq3 0).1
    rw [a', b', (x 0).2.1, (y 0).2.1]
  obtain ⟨σ, hσ1, hσ2⟩ := p337_ind he (p337_par_pres he h0)
  refine ⟨σ, hσ1, ?_⟩
  intro i
  apply Subtype.ext
  rw [hσ2]
  have h1 := hek (2 * i.val) (by have := i.isLt; omega)
  have h2 := hek (2 * i.val + 1) (by have := i.isLt; omega)
  rw [(hp3 i).1, (hq3 i).1] at h1
  rw [(hp3 i).2, (hq3 i).2] at h2
  exact Prod.ext h1 h2

/-! ## M5: universality -/

theorem p337_altE_even {V : Type} {m : ℕ} (v : Fin (m + 1) → V) (i : Fin m)
    (h : Even (i : ℕ)) :
    OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v true i
      = (v i.castSucc, v i.succ) := by
  unfold OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge
  exact if_pos ⟨fun _ => rfl, fun _ => h⟩

theorem p337_altE_odd {V : Type} {m : ℕ} (v : Fin (m + 1) → V) (i : Fin m)
    (h : ¬ Even (i : ℕ)) :
    OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v true i
      = (v i.succ, v i.castSucc) := by
  unfold OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge
  exact if_neg (fun hh => h (hh.2 rfl))

/-- A chain of arcs `g 0, .., g k` in which consecutive arcs are linked through
`Adj (g (i+1)).1 (g i).2` gives an alternating walk through `g 0` and `g k`. -/
theorem p337_alt {V : Type} (D : Digraph V) (k : ℕ) (g : ℕ → V × V)
    (h1 : ∀ i, i ≤ k → D.Adj (g i).1 (g i).2)
    (h2 : ∀ i, i < k → D.Adj (g (i + 1)).1 (g i).2) :
    ∃ (m : ℕ) (v : Fin (m + 1) → V) (fwd : Bool),
      (∀ i, D.Adj (OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd i).1
        (OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd i).2) ∧
      (∃ i, OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd i = g 0) ∧
      ∃ j, OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd j = g k := by
  let w : ℕ → V := fun j => if j % 2 = 0 then (g (j / 2)).1 else (g (j / 2)).2
  have we : ∀ i, w (2 * i) = (g i).1 := by
    intro i
    show (if (2 * i) % 2 = 0 then (g ((2 * i) / 2)).1 else (g ((2 * i) / 2)).2) = _
    rw [if_pos (by omega), show (2 * i) / 2 = i by omega]
  have wo : ∀ i, w (2 * i + 1) = (g i).2 := by
    intro i
    show (if (2 * i + 1) % 2 = 0 then (g ((2 * i + 1) / 2)).1 else (g ((2 * i + 1) / 2)).2) = _
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  refine ⟨2 * k + 1, fun j => w j.val, true, ?_, ⟨⟨0, by omega⟩, ?_⟩, ⟨⟨2 * k, by omega⟩, ?_⟩⟩
  · intro i
    have hi := i.isLt
    obtain ⟨j, hj⟩ : ∃ j, i.val = 2 * j ∨ i.val = 2 * j + 1 := ⟨i.val / 2, by omega⟩
    rcases hj with hj | hj
    · have hE : Even (i : ℕ) := ⟨j, by omega⟩
      rw [p337_altE_even _ i hE]
      show D.Adj (w i.val) (w (i.val + 1))
      rw [hj, we, wo]
      exact h1 j (by omega)
    · have hO : ¬ Even (i : ℕ) := by
        rintro ⟨r, hr⟩
        omega
      rw [p337_altE_odd _ i hO]
      show D.Adj (w (i.val + 1)) (w i.val)
      rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, we, wo]
      exact h2 j (by omega)
  · have hE : Even ((⟨0, by omega⟩ : Fin (2 * k + 1)) : ℕ) := ⟨0, rfl⟩
    rw [p337_altE_even _ _ hE]
    have a : w 0 = (g 0).1 := we 0
    have b : w 1 = (g 0).2 := wo 0
    show (w 0, w 1) = g 0
    rw [a, b]
  · have hE : Even ((⟨2 * k, by omega⟩ : Fin (2 * k + 1)) : ℕ) := ⟨k, by show 2 * k = k + k; omega⟩
    rw [p337_altE_even _ _ hE]
    show (w (2 * k), w (2 * k + 1)) = g k
    rw [we, wo]

/-- Two vertices with a common out-neighbour. -/
def p337_Lk {V : Type} (D : Digraph V) (e e' : V) : Prop := ∃ h, D.Adj e h ∧ D.Adj e' h

theorem p337_lk_seq {V : Type} (D : Digraph V) {e e' : V}
    (hc : Relation.ReflTransGen (p337_Lk D) e e') :
    ∀ f', D.Adj e' f' → ∃ (k : ℕ) (g : ℕ → V × V), (g 0).1 = e ∧ g k = (e', f') ∧
      (∀ i, i ≤ k → D.Adj (g i).1 (g i).2) ∧ ∀ i, i < k → D.Adj (g (i + 1)).1 (g i).2 := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro f' hf'
    exact ⟨0, fun _ => (e', f'), rfl, rfl, fun i _ => hf', fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @head a c hab _ ih =>
    intro f' hf'
    obtain ⟨k, g, g0, gk, ga, gl⟩ := ih f' hf'
    obtain ⟨h, h1, h2⟩ := hab
    refine ⟨k + 1, fun i => match i with
      | 0 => (a, h)
      | j + 1 => g j, rfl, gk, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact h1
      | succ j => exact ga j (by omega)
    · intro i hi
      cases i with
      | zero =>
        show D.Adj (g 0).1 h
        rw [g0]
        exact h2
      | succ j => exact gl j (by omega)

theorem p337_lk_walk {V : Type} (D : Digraph V) {e e' f f' : V}
    (hc : Relation.ReflTransGen (p337_Lk D) e e') (hf : D.Adj e f) (hf' : D.Adj e' f') :
    ∃ (m : ℕ) (v : Fin (m + 1) → V) (fwd : Bool),
      (∀ i, D.Adj (OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd i).1
        (OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd i).2) ∧
      (∃ i, OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd i = (e, f)) ∧
      ∃ j, OMA.S_opg_universal_highly_arc_transitive_digraphs.altEdge v fwd j = (e', f') := by
  obtain ⟨k, g, g0, gk, ga, gl⟩ := p337_lk_seq D hc f' hf'
  have ha : ∀ i, i ≤ k + 1 → D.Adj
      ((fun i : ℕ => match i with
        | 0 => (e, f)
        | j + 1 => g j) i).1
      ((fun i : ℕ => match i with
        | 0 => (e, f)
        | j + 1 => g j) i).2 := by
    intro i hi
    cases i with
    | zero => exact hf
    | succ j => exact ga j (by omega)
  have hl : ∀ i, i < k + 1 → D.Adj
      ((fun i : ℕ => match i with
        | 0 => (e, f)
        | j + 1 => g j) (i + 1)).1
      ((fun i : ℕ => match i with
        | 0 => (e, f)
        | j + 1 => g j) i).2 := by
    intro i hi
    cases i with
    | zero =>
      show D.Adj (g 0).1 f
      rw [g0]
      exact hf
    | succ j => exact gl j (by omega)
  obtain ⟨m, v, fwd, h1, ⟨i, hi⟩, ⟨j, hj⟩⟩ := p337_alt D (k + 1) _ ha hl
  exact ⟨m, v, fwd, h1, ⟨i, hi⟩, ⟨j, hj.trans gk⟩⟩

theorem p337_shA {e e' : p337_V} (h : e.1.2 = e'.1.2) :
    Relation.ReflTransGen (p337_Lk p337_D) e e' := by
  by_cases hx : e.1.1 = e'.1.1
  · have hee : e = e' := Subtype.ext (Prod.ext hx h)
    rw [hee]
  · obtain ⟨v, hv, hv1, hv2⟩ := p337_nb3 e.1.2 e.1.1 e'.1.1
    obtain ⟨y, hy, hy1, _⟩ := p337_nb3 v e.1.2 e.1.2
    have hpv : p337_par v = true := by
      rw [p337_tadj_par hv, p337_tadj_par e.2.2, e.2.1]
      rfl
    have hv' : p337_TAdj e'.1.2 v := by
      rw [← h]
      exact hv
    have hy1' : y ≠ e'.1.2 := by
      rw [← h]
      exact hy1
    exact Relation.ReflTransGen.single ⟨⟨(v, y), hpv, hy⟩,
      p337_adj_iff.2 ⟨hv, fun hh => hv1 hh.symm, hy1⟩,
      p337_adj_iff.2 ⟨hv', fun hh => hv2 hh.symm, hy1'⟩⟩

theorem p337_share {e e' : p337_V} (h : e.1.1 = e'.1.1 ∨ e.1.2 = e'.1.2) :
    Relation.ReflTransGen (p337_Lk p337_D) e e' := by
  rcases h with h | h
  · obtain ⟨x1, hx1, hx1n, _⟩ := p337_nb3 e.1.2 e.1.1 e.1.1
    obtain ⟨x2, hx2, hx2n, _⟩ := p337_nb3 e'.1.2 e.1.1 e.1.1
    obtain ⟨y, hy, hy1, hy2⟩ := p337_nb3 e.1.1 e.1.2 e'.1.2
    have hpu : p337_par e.1.2 = false := by
      rw [p337_tadj_par e.2.2, e.2.1]
      rfl
    have hpu' : p337_par e'.1.2 = false := by
      rw [p337_tadj_par e'.2.2, e'.2.1]
      rfl
    have hp1 : p337_par x1 = true := by
      rw [p337_tadj_par hx1, hpu]
      rfl
    have hp2 : p337_par x2 = true := by
      rw [p337_tadj_par hx2, hpu']
      rfl
    have s1 : Relation.ReflTransGen (p337_Lk p337_D) e ⟨(x1, e.1.2), hp1, p337_tadj_symm hx1⟩ :=
      p337_shA rfl
    have s3 : Relation.ReflTransGen (p337_Lk p337_D) ⟨(x2, e'.1.2), hp2, p337_tadj_symm hx2⟩ e' :=
      p337_shA rfl
    have t : p337_TAdj e'.1.2 e.1.1 := by
      rw [h]
      exact p337_tadj_symm e'.2.2
    have s2 : p337_Lk p337_D ⟨(x1, e.1.2), hp1, p337_tadj_symm hx1⟩
        ⟨(x2, e'.1.2), hp2, p337_tadj_symm hx2⟩ :=
      ⟨⟨(e.1.1, y), e.2.1, hy⟩, p337_adj_iff.2 ⟨p337_tadj_symm e.2.2, hx1n, hy1⟩,
        p337_adj_iff.2 ⟨t, hx2n, hy2⟩⟩
    exact s1.trans ((Relation.ReflTransGen.single s2).trans s3)
  · exact p337_shA h

theorem p337_inc (w : p337_T) (hw : Relation.ReflTransGen p337_TAdj p337_T.root w) :
    ∀ e : p337_V, (e.1.1 = w ∨ e.1.2 = w) →
      Relation.ReflTransGen (p337_Lk p337_D) e p337_e0 := by
  induction hw with
  | refl =>
    intro e he
    rcases he with he | he
    · exfalso
      have h1 := e.2.1
      rw [he] at h1
      exact Bool.noConfusion h1
    · exact p337_share (Or.inr he)
  | @tail b c _ hbc ih =>
    intro e he
    obtain ⟨e2, hb2, hc2⟩ : ∃ e2 : p337_V, (e2.1.1 = b ∨ e2.1.2 = b) ∧
        (e2.1.1 = c ∨ e2.1.2 = c) := by
      by_cases hpb : p337_par b = true
      · exact ⟨⟨(b, c), hpb, hbc⟩, Or.inl rfl, Or.inr rfl⟩
      · have hpc : p337_par c = true := by
          rw [Bool.not_eq_true] at hpb
          rw [p337_tadj_par hbc, hpb]
          rfl
        exact ⟨⟨(c, b), hpc, p337_tadj_symm hbc⟩, Or.inr rfl, Or.inl rfl⟩
    have s2 := ih e2 hb2
    have s1 : Relation.ReflTransGen (p337_Lk p337_D) e e2 := by
      rcases he with he | he <;> rcases hc2 with hc2 | hc2
      · exact p337_share (Or.inl (he.trans hc2.symm))
      · exfalso
        have h1 := e.2.1
        have h2 := p337_tadj_par e2.2.2
        rw [e2.2.1] at h2
        rw [he, ← hc2, h2] at h1
        exact Bool.noConfusion h1
      · exfalso
        have h1 := e2.2.1
        have h2 := p337_tadj_par e.2.2
        rw [e.2.1] at h2
        rw [hc2, ← he, h2] at h1
        exact Bool.noConfusion h1
      · exact p337_share (Or.inr (he.trans hc2.symm))
    exact s1.trans s2

theorem p337_all (e e' : p337_V) : Relation.ReflTransGen (p337_Lk p337_D) e e' :=
  (p337_inc _ (p337_conn _) e (Or.inl rfl)).trans
    (p337_rtg_symm (fun _ _ h => ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩)
      (p337_inc _ (p337_conn _) e' (Or.inl rfl)))

theorem p337_univ : OMA.S_opg_universal_highly_arc_transitive_digraphs.IsUniversal p337_D := by
  intro a b c d hab hcd
  exact p337_lk_walk p337_D (p337_all a c) hab hcd

end OpgUniversalHATCorrected

open OMA.S_opg_universal_highly_arc_transitive_digraphs OpgUniversalHATCorrected in
theorem OMA.solution : type_of% @OMA.S_opg_universal_highly_arc_transitive_digraphs.main := by
  exact ⟨p337_V, p337_D, p337_D_irrefl, p337_D_nodigon, p337_D_edge, p337_locfin, p337_hat,
    p337_univ⟩
