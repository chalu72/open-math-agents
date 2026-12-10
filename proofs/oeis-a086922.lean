import OMAStatements.S_oeis_a086922

import Mathlib

/-!
# OEIS A086922: the table m(n,k), k = 0..5, of idempotent (0,1) matrices with k ones (rows 4 and 5 corrected)

A (0,1) matrix is idempotent iff its ones form a transitive relation with unique midpoints; the midpoint of a one is a
diagonal one, so a matrix with k ones has at most k active indices and m(n,k) = sum_{j <= k} C(n,j) c(j,k).
The numbers c(j,k), j <= k <= 5, are computed in the kernel by a list-based counter.
-/

namespace A086922Corrected
open OMA.S_oeis_a086922


/-- First-order form of idempotency of the (0,1) matrix whose set of ones is `T`:
transitive, every one has a midpoint, the midpoint is unique. -/
def idT {α : Type} (T : Finset (α × α)) : Prop :=
  (∀ i l j, (i, l) ∈ T → (l, j) ∈ T → (i, j) ∈ T) ∧
  (∀ i j, (i, j) ∈ T → ∃ l, (i, l) ∈ T ∧ (l, j) ∈ T) ∧
  (∀ i j l l', (i, l) ∈ T → (l, j) ∈ T → (i, l') ∈ T → (l', j) ∈ T → l = l')

/-- The active indices: those with a non-zero row or column. -/
def actT {α : Type} [DecidableEq α] (T : Finset (α × α)) : Finset α :=
  T.image Prod.fst ∪ T.image Prod.snd

def suppT {n : ℕ} (A : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 = true

theorem mem_suppT {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    (i, j) ∈ suppT A ↔ A i j = true := by
  unfold suppT
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mul_entry {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    (toMatrix A * toMatrix A) i j =
      (((Finset.univ.filter fun l => A i l = true ∧ A l j = true).card : ℕ) : ℝ) := by
  rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [toMatrix, Matrix.of_apply]
  cases A i l <;> cases A l j <;> simp

theorem idem_iff {n : ℕ} (A : Fin n → Fin n → Bool) :
    toMatrix A * toMatrix A = toMatrix A ↔ idT (suppT A) := by
  have key : toMatrix A * toMatrix A = toMatrix A ↔
      ∀ i j, (Finset.univ.filter fun l => A i l = true ∧ A l j = true).card =
        if A i j = true then 1 else 0 := by
    rw [← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [mul_entry]
    have h : toMatrix A i j = (((if A i j = true then 1 else 0 : ℕ)) : ℝ) := by
      simp only [toMatrix, Matrix.of_apply]
      split_ifs <;> simp
    rw [h, Nat.cast_inj]
  rw [key]
  unfold idT
  simp only [mem_suppT]
  constructor
  · intro h
    have htr : ∀ i l j, A i l = true → A l j = true → A i j = true := by
      intro i l j h1 h2
      by_contra h3
      have h4 := h i j
      rw [if_neg h3, Finset.card_eq_zero] at h4
      have hl : l ∈ Finset.univ.filter fun l => A i l = true ∧ A l j = true :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
      rw [h4] at hl
      exact Finset.notMem_empty _ hl
    refine ⟨htr, ?_, ?_⟩
    · intro i j h1
      have h4 := h i j
      rw [if_pos h1] at h4
      have h5 : 0 < (Finset.univ.filter fun l => A i l = true ∧ A l j = true).card := by omega
      obtain ⟨l, hl⟩ := Finset.card_pos.1 h5
      exact ⟨l, (Finset.mem_filter.1 hl).2⟩
    · intro i j l l' h1 h2 h3 h4
      have h5 := h i j
      rw [if_pos (htr i l j h1 h2)] at h5
      exact Finset.card_le_one.1 (le_of_eq h5) l (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩) l'
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩)
  · rintro ⟨h1, h2, h3⟩ i j
    by_cases hij : A i j = true
    · rw [if_pos hij]
      obtain ⟨l, hl1, hl2⟩ := h2 i j hij
      rw [Finset.card_eq_one]
      refine ⟨l, ?_⟩
      ext l'
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, a, b⟩
        exact h3 i j l' l a b hl1 hl2
      · rintro rfl
        exact ⟨Finset.mem_univ _, hl1, hl2⟩
    · rw [if_neg hij, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro l _ ⟨a, b⟩
      exact hij (h1 i l j a b)

open Classical in
/-- Step A: `m n k` counts the `k`-element sets of cells satisfying `idT`. -/
theorem m_eq (n k : ℕ) :
    m n k = (((Finset.univ : Finset (Fin n × Fin n)).powersetCard k).filter idT).card := by
  unfold m
  let e : (Fin n → Fin n → Bool) ≃ Finset (Fin n × Fin n) :=
    { toFun := suppT
      invFun := fun T i j => decide ((i, j) ∈ T)
      left_inv := by
        intro A
        funext i j
        by_cases h : A i j = true
        · rw [h, decide_eq_true_eq, mem_suppT]; exact h
        · rw [Bool.not_eq_true] at h
          rw [h, decide_eq_false_iff_not, mem_suppT, h]; exact Bool.false_ne_true
      right_inv := by
        intro T
        ext ⟨i, j⟩
        rw [mem_suppT, decide_eq_true_eq] }
  have h1 : Nat.card {A : Fin n → Fin n → Bool // ones A = k ∧ toMatrix A * toMatrix A = toMatrix A} =
      Nat.card {T : Finset (Fin n × Fin n) // T.card = k ∧ idT T} :=
    Nat.card_congr (e.subtypeEquiv fun A => and_congr Iff.rfl (idem_iff A))
  rw [h1]
  refine Nat.subtype_card _ fun T => ?_
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.1⟩, h.2⟩⟩

theorem mem_actT {α : Type} [DecidableEq α] {T : Finset (α × α)} {i : α} :
    i ∈ actT T ↔ (∃ j, (i, j) ∈ T) ∨ (∃ j, (j, i) ∈ T) := by
  unfold actT
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨⟨a, b⟩, h, rfl⟩ | ⟨⟨a, b⟩, h, rfl⟩)
    · exact Or.inl ⟨b, h⟩
    · exact Or.inr ⟨a, h⟩
  · rintro (⟨j, h⟩ | ⟨j, h⟩)
    · exact Or.inl ⟨(i, j), h, rfl⟩
    · exact Or.inr ⟨(j, i), h, rfl⟩

theorem actT_univ_iff {α : Type} [Fintype α] [DecidableEq α] (T : Finset (α × α)) :
    actT T = Finset.univ ↔ ∀ i, (∃ j, (i, j) ∈ T) ∨ (∃ j, (j, i) ∈ T) := by
  rw [Finset.eq_univ_iff_forall]
  exact forall_congr' fun i => mem_actT

/-- The midpoint of a one is a diagonal one. -/
theorem idT_diag {α : Type} {T : Finset (α × α)} (h : idT T) {i j : α} (hij : (i, j) ∈ T) :
    ∃ l, (i, l) ∈ T ∧ (l, l) ∈ T ∧ (l, j) ∈ T := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨l, a, b⟩ := h2 i j hij
  obtain ⟨l', a', b'⟩ := h2 i l a
  have e : l' = l := h3 i j l' l a' (h1 l' l j b' b) a b
  subst e
  exact ⟨l', a, b', b⟩

/-- Step B: an idempotent (0,1) matrix has at most as many active indices as ones. -/
theorem actT_card_le {α : Type} [DecidableEq α] {T : Finset (α × α)} (h : idT T) :
    (actT T).card ≤ T.card := by
  classical
  have hsub : actT T ⊆
      T.image (fun p : α × α => if (p.2, p.2) ∈ T ∧ (p.1, p.1) ∉ T then p.1 else p.2) := by
    intro i hi
    rw [Finset.mem_image]
    by_cases hd : (i, i) ∈ T
    · refine ⟨(i, i), hd, ?_⟩
      simp
    · rcases mem_actT.1 hi with ⟨j, hj⟩ | ⟨j, hj⟩
      · obtain ⟨l, a, b, _⟩ := idT_diag h hj
        refine ⟨(i, l), a, ?_⟩
        simp [b, hd]
      · obtain ⟨l, _, b, c⟩ := idT_diag h hj
        refine ⟨(l, i), c, ?_⟩
        simp [hd]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem mem_map_pair {α β : Type} (e : α ↪ β) (T : Finset (α × α)) (x y : β) :
    (x, y) ∈ T.map (e.prodMap e) ↔ ∃ a b, (a, b) ∈ T ∧ e a = x ∧ e b = y := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, hab⟩
    rw [Function.Embedding.coe_prodMap, Prod.map_apply, Prod.mk.injEq] at hab
    exact ⟨a, b, h, hab.1, hab.2⟩
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact ⟨(a, b), h, rfl⟩

theorem mem_map_pair' {α β : Type} (e : α ↪ β) (T : Finset (α × α)) (a b : α) :
    (e a, e b) ∈ T.map (e.prodMap e) ↔ (a, b) ∈ T := by
  rw [mem_map_pair]
  constructor
  · rintro ⟨a', b', h, ha, hb⟩
    rw [← e.injective ha, ← e.injective hb]
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

theorem idT_map {α β : Type} (e : α ↪ β) (T : Finset (α × α)) :
    idT (T.map (e.prodMap e)) ↔ idT T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i l j a b
      exact (mem_map_pair' e T i j).1
        (h1 (e i) (e l) (e j) ((mem_map_pair' e T i l).2 a) ((mem_map_pair' e T l j).2 b))
    · intro i j a
      obtain ⟨l, hl1, hl2⟩ := h2 (e i) (e j) ((mem_map_pair' e T i j).2 a)
      obtain ⟨a1, b1, hab, ha1, rfl⟩ := (mem_map_pair e T _ _).1 hl1
      have e1 := e.injective ha1
      subst e1
      exact ⟨b1, hab, (mem_map_pair' e T _ _).1 hl2⟩
    · intro i j l l' a b c d
      exact e.injective (h3 (e i) (e j) (e l) (e l') ((mem_map_pair' e T _ _).2 a)
        ((mem_map_pair' e T _ _).2 b) ((mem_map_pair' e T _ _).2 c) ((mem_map_pair' e T _ _).2 d))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i l j a b
      obtain ⟨a1, b1, hab, rfl, rfl⟩ := (mem_map_pair e T _ _).1 a
      obtain ⟨a2, b2, hab2, ha2, rfl⟩ := (mem_map_pair e T _ _).1 b
      have e1 := e.injective ha2
      subst e1
      exact (mem_map_pair' e T _ _).2 (h1 _ _ _ hab hab2)
    · intro i j a
      obtain ⟨a1, b1, hab, rfl, rfl⟩ := (mem_map_pair e T _ _).1 a
      obtain ⟨l, hl1, hl2⟩ := h2 a1 b1 hab
      exact ⟨e l, (mem_map_pair' e T _ _).2 hl1, (mem_map_pair' e T _ _).2 hl2⟩
    · intro i j l l' a b c d
      obtain ⟨a1, b1, hab, rfl, rfl⟩ := (mem_map_pair e T _ _).1 a
      obtain ⟨a2, b2, hab2, ha2, rfl⟩ := (mem_map_pair e T _ _).1 b
      obtain ⟨a3, b3, hab3, ha3, rfl⟩ := (mem_map_pair e T _ _).1 c
      obtain ⟨a4, b4, hab4, ha4, hb4⟩ := (mem_map_pair e T _ _).1 d
      have e1 := e.injective ha2
      subst e1
      have e2 := e.injective ha3
      subst e2
      have e3 := e.injective ha4
      subst e3
      have e4 := e.injective hb4
      subst e4
      exact congrArg e (h3 _ _ _ _ hab hab2 hab3 hab4)

theorem actT_map {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ↪ β) (T : Finset (α × α)) :
    actT (T.map (e.prodMap e)) = (actT T).map e := by
  ext x
  rw [mem_actT, Finset.mem_map]
  constructor
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (mem_map_pair e T _ _).1 h
      exact ⟨a, mem_actT.2 (Or.inl ⟨b, hab⟩), rfl⟩
    · obtain ⟨a, b, hab, rfl, rfl⟩ := (mem_map_pair e T _ _).1 h
      exact ⟨b, mem_actT.2 (Or.inr ⟨a, hab⟩), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rcases mem_actT.1 ha with ⟨b, h⟩ | ⟨b, h⟩
    · exact Or.inl ⟨e b, (mem_map_pair' e T _ _).2 h⟩
    · exact Or.inr ⟨e b, (mem_map_pair' e T _ _).2 h⟩

open Classical in
/-- `cF j k`: idempotent `j x j` (0,1) matrices with `k` ones in which every index is active. -/
noncomputable def cF (j k : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin j × Fin j)).powersetCard k).filter
    (fun T => idT T ∧ actT T = Finset.univ)).card

open Classical in
theorem fiber_card {n j k : ℕ} (S : Finset (Fin n)) (hS : S.card = j) :
    ((((Finset.univ : Finset (Fin n × Fin n)).powersetCard k).filter idT).filter
      (fun T => actT T = S)).card = cF j k := by
  unfold cF
  symm
  obtain ⟨e, hS'⟩ : ∃ e : Fin j ↪ Fin n, (Finset.univ : Finset (Fin j)).map e = S :=
    ⟨_, Finset.map_orderEmbOfFin_univ S hS⟩
  refine Finset.card_bij (fun T _ => T.map (e.prodMap e)) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨_, hk⟩, hid, hact⟩ := hT
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, (idT_map e T).2 hid⟩, ?_⟩
    · rw [Finset.card_map]; exact hk
    · rw [actT_map, hact, hS']
  · intro T1 _ T2 _ h
    exact Finset.map_injective _ h
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨⟨_, hk⟩, hid⟩, hact⟩ := hT
    have hsub : T ⊆ (Finset.univ : Finset (Fin j × Fin j)).map (e.prodMap e) := by
      intro p hp
      obtain ⟨x, y⟩ := p
      have hx : x ∈ S := by rw [← hact]; exact mem_actT.2 (Or.inl ⟨y, hp⟩)
      have hy : y ∈ S := by rw [← hact]; exact mem_actT.2 (Or.inr ⟨x, hp⟩)
      rw [← hS', Finset.mem_map] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      exact (mem_map_pair' e Finset.univ a b).2 (Finset.mem_univ _)
    obtain ⟨T', _, rfl⟩ := Finset.subset_map_iff.1 hsub
    refine ⟨T', ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    rw [Finset.card_map] at hk
    refine ⟨⟨Finset.subset_univ _, hk⟩, (idT_map e T').1 hid, ?_⟩
    rw [actT_map, ← hS'] at hact
    exact Finset.map_injective e hact

open Classical in
theorem count_decomp (n k : ℕ) :
    (((Finset.univ : Finset (Fin n × Fin n)).powersetCard k).filter idT).card =
      ∑ j ∈ Finset.range (n + 1), n.choose j * cF j k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := actT)
    (t := (Finset.univ : Finset (Fin n)).powerset) (fun T _ => Finset.mem_powerset.2 (Finset.subset_univ _))]
  rw [Finset.sum_congr rfl (fun S _ => fiber_card (k := k) S rfl)]
  rw [Finset.sum_powerset_apply_card (fun j => cF j k)]
  simp only [Finset.card_fin, smul_eq_mul]

theorem cF_zero {j k : ℕ} (h : k < j) : cF j k = 0 := by
  classical
  unfold cF
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro T hT ⟨hid, hact⟩
  have h1 := actT_card_le hid
  rw [hact, Finset.card_fin, (Finset.mem_powersetCard.1 hT).2] at h1
  omega

/-- Steps A-C: `m n k = sum_{j <= k} C(n,j) cF j k`. -/
theorem m_sum (n k : ℕ) : m n k = ∑ j ∈ Finset.range (k + 1), n.choose j * cF j k := by
  rw [m_eq, count_decomp]
  have hz : ∀ j, min n k < j → n.choose j * cF j k = 0 := by
    intro j hj
    rcases Nat.lt_or_ge n j with h | h
    · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    · rw [cF_zero (by omega), mul_zero]
  have key : ∀ N, min n k + 1 ≤ N →
      ∑ j ∈ Finset.range (min n k + 1), n.choose j * cF j k =
        ∑ j ∈ Finset.range N, n.choose j * cF j k := by
    intro N hN
    refine Finset.sum_subset (Finset.range_subset_range.2 hN) (fun j _ hj => hz j ?_)
    rw [Finset.mem_range] at hj
    omega
  rw [← key (n + 1) (by omega), ← key (k + 1) (by omega)]

/-- Counting the `k`-subsets of a list that satisfy a Boolean test (kernel friendly). -/
def cntL {β : Type} (Pb : List β → Bool) : ℕ → List β → List β → ℕ
  | 0, _, acc => if Pb acc then 1 else 0
  | _ + 1, [], _ => 0
  | k + 1, x :: xs, acc => cntL Pb (k + 1) xs acc + cntL Pb k xs (x :: acc)

theorem cntL_zero_eq {β : Type} [DecidableEq β] (P : Finset β → Prop) [DecidablePred P] (Pb : List β → Bool)
    (hP : ∀ l, Pb l = true ↔ P l.toFinset) (l acc : List β) :
    cntL Pb 0 l acc = ((l.toFinset.powersetCard 0).filter (fun U => P (U ∪ acc.toFinset))).card := by
  have h0 : cntL Pb 0 l acc = if Pb acc = true then 1 else 0 := by
    cases l <;> rfl
  rw [h0, Finset.powersetCard_zero, Finset.filter_singleton, Finset.empty_union]
  by_cases h : P acc.toFinset
  · rw [if_pos ((hP acc).2 h), if_pos h, Finset.card_singleton]
  · rw [if_neg (fun h' => h ((hP acc).1 h')), if_neg h, Finset.card_empty]

theorem cntL_eq {β : Type} [DecidableEq β] (P : Finset β → Prop) [DecidablePred P] (Pb : List β → Bool)
    (hP : ∀ l, Pb l = true ↔ P l.toFinset) (l : List β) :
    ∀ (k : ℕ) (acc : List β), l.Nodup →
      cntL Pb k l acc =
        ((l.toFinset.powersetCard k).filter (fun U => P (U ∪ acc.toFinset))).card := by
  induction l with
  | nil =>
    intro k acc _
    cases k with
    | zero => exact cntL_zero_eq P Pb hP [] acc
    | succ k =>
      show 0 = _
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U hU
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hU
      rw [List.toFinset_nil, Finset.subset_empty] at h1
      rw [h1, Finset.card_empty] at h2
      omega
  | cons x xs ih =>
    intro k acc hnd
    cases k with
    | zero => exact cntL_zero_eq P Pb hP (x :: xs) acc
    | succ k =>
      have hx : x ∉ xs.toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 hnd).1
      have hxs : xs.Nodup := (List.nodup_cons.1 hnd).2
      have e2 : ∀ U : Finset β, U ∪ (x :: acc).toFinset = insert x U ∪ acc.toFinset := by
        intro U
        rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
      have e3 : ((xs.toFinset.powersetCard k).filter (fun U => P (U ∪ (x :: acc).toFinset))) =
          ((xs.toFinset.powersetCard k).filter (fun U => P (insert x U ∪ acc.toFinset))) := by
        ext U
        rw [Finset.mem_filter, Finset.mem_filter, e2]
      have hd : Disjoint ((xs.toFinset.powersetCard (k + 1)).filter (fun U => P (U ∪ acc.toFinset)))
          (((xs.toFinset.powersetCard k).image (insert x)).filter
            (fun U => P (U ∪ acc.toFinset))) := by
        rw [Finset.disjoint_left]
        intro U hU hU'
        have h1 : x ∉ U := fun h' =>
          hx ((Finset.mem_powersetCard.1 (Finset.mem_filter.1 hU).1).1 h')
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hU').1
        exact h1 (Finset.mem_insert_self x V)
      have hi : Set.InjOn (insert x : Finset β → Finset β)
          (((xs.toFinset.powersetCard k).filter
            (fun U => P (insert x U ∪ acc.toFinset)) : Finset (Finset β)) : Set (Finset β)) := by
        intro U hU V hV h
        have hU' : x ∉ U := fun h' =>
          hx ((Finset.mem_powersetCard.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hU)).1).1 h')
        have hV' : x ∉ V := fun h' =>
          hx ((Finset.mem_powersetCard.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hV)).1).1 h')
        rw [← Finset.erase_insert hU', ← Finset.erase_insert hV']
        exact congrArg (fun W => Finset.erase W x) h
      show cntL Pb (k + 1) xs acc + cntL Pb k xs (x :: acc) = _
      rw [ih (k + 1) acc hxs, ih k (x :: acc) hxs, e3, List.toFinset_cons,
        Finset.powersetCard_succ_insert hx, Finset.filter_union, Finset.card_union_of_disjoint hd,
        Finset.filter_image, Finset.card_image_of_injOn hi]

def memB {j : ℕ} (l : List (Fin j × Fin j)) (a b : Fin j) : Bool :=
  l.any (fun r => Nat.beq r.1.val a.val && Nat.beq r.2.val b.val)

theorem memB_iff {j : ℕ} (l : List (Fin j × Fin j)) (a b : Fin j) :
    memB l a b = true ↔ (a, b) ∈ l := by
  unfold memB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨r1, r2⟩, hr, h⟩
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    have e1 : r1 = a := Fin.ext h.1
    have e2 : r2 = b := Fin.ext h.2
    rw [← e1, ← e2]
    exact hr
  · intro h
    refine ⟨(a, b), h, ?_⟩
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
    exact ⟨rfl, rfl⟩

theorem memB_false {j : ℕ} (l : List (Fin j × Fin j)) (a b : Fin j) :
    memB l a b = false ↔ (a, b) ∉ l := by
  rw [← memB_iff, Bool.not_eq_true]

theorem eqb_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

/-- Boolean test: `l` is the set of ones of an idempotent matrix with every index active. -/
def okB {j : ℕ} (l : List (Fin j × Fin j)) : Bool :=
  l.all (fun p => l.any (fun q => Nat.beq q.1.val p.1.val && memB l q.2 p.2)) &&
  l.all (fun p => l.all (fun q => !(Nat.beq p.2.val q.1.val) || memB l p.1 q.2)) &&
  l.all (fun p => l.all (fun q => !(Nat.beq p.1.val q.1.val) || Nat.beq p.2.val q.2.val ||
    l.all (fun r => !(Nat.beq r.1.val p.2.val) || !(memB l q.2 r.2)))) &&
  (List.finRange j).all (fun i => l.any (fun p => Nat.beq p.1.val i.val || Nat.beq p.2.val i.val))

theorem okB_iff {j : ℕ} (l : List (Fin j × Fin j)) :
    okB l = true ↔ (idT l.toFinset ∧ actT l.toFinset = Finset.univ) := by
  have h : okB l = true ↔
      ((∀ p ∈ l, ∃ q ∈ l, q.1 = p.1 ∧ (q.2, p.2) ∈ l) ∧
       (∀ p ∈ l, ∀ q ∈ l, p.2 ≠ q.1 ∨ (p.1, q.2) ∈ l) ∧
       (∀ p ∈ l, ∀ q ∈ l, (p.1 ≠ q.1 ∨ p.2 = q.2) ∨ ∀ r ∈ l, r.1 ≠ p.2 ∨ (q.2, r.2) ∉ l) ∧
       (∀ i : Fin j, ∃ p ∈ l, p.1 = i ∨ p.2 = i)) := by
    simp only [okB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Nat.beq_eq, Fin.val_inj,
      memB_iff, Prod.exists, ↓existsAndEq, true_and, Prod.forall, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, eqb_false_iff, ne_eq, memB_false, and_assoc,
      List.mem_finRange, forall_const]
  rw [h, actT_univ_iff]
  unfold idT
  simp only [List.mem_toFinset]
  constructor
  · rintro ⟨h2, h1, h3, h4⟩
    refine ⟨⟨fun a b c hab hbc => ?_, fun a b hab => ?_, fun a b c d hac hcb had hdb => ?_⟩,
      fun i => ?_⟩
    · rcases h1 (a, b) hab (b, c) hbc with h | h
      · exact (h rfl).elim
      · exact h
    · obtain ⟨⟨q1, q2⟩, hq, hq1, hq2⟩ := h2 (a, b) hab
      have e1 : q1 = a := hq1
      subst e1
      exact ⟨q2, hq, hq2⟩
    · rcases h3 (a, c) hac (a, d) had with (h | h) | h
      · exact (h rfl).elim
      · exact h
      · rcases h (c, b) hcb with h' | h'
        · exact (h' rfl).elim
        · exact (h' hdb).elim
    · obtain ⟨⟨p1, p2⟩, hp, h | h⟩ := h4 i
      · have e1 : p1 = i := h
        subst e1
        exact Or.inl ⟨p2, hp⟩
      · have e1 : p2 = i := h
        subst e1
        exact Or.inr ⟨p1, hp⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_, fun p hp q hq => ?_, fun i => ?_⟩
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨c, hc1, hc2⟩ := h2 p1 p2 hp
      exact ⟨(p1, c), hc1, rfl, hc2⟩
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      by_cases h : p2 = q1
      · subst h
        exact Or.inr (h1 _ _ _ hp hq)
      · exact Or.inl h
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      by_cases h : p1 = q1
      · subst h
        by_cases h' : p2 = q2
        · exact Or.inl (Or.inr h')
        · refine Or.inr fun r hr => ?_
          obtain ⟨r1, r2⟩ := r
          by_cases h'' : r1 = p2
          · subst h''
            exact Or.inr fun hm => h' (h3 _ _ _ _ hp hr hq hm)
          · exact Or.inl h''
      · exact Or.inl (Or.inl h)
    · rcases h4 i with ⟨b, h⟩ | ⟨b, h⟩
      · exact ⟨(i, b), h, Or.inl rfl⟩
      · exact ⟨(b, i), h, Or.inr rfl⟩

def cellsL (j : ℕ) : List (Fin j × Fin j) := List.finRange j ×ˢ List.finRange j

theorem cellsL_nodup (j : ℕ) : (cellsL j).Nodup :=
  (List.nodup_finRange j).product (List.nodup_finRange j)

theorem cellsL_toFinset (j : ℕ) : (cellsL j).toFinset = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  rintro ⟨a, b⟩
  rw [List.mem_toFinset]
  exact List.mem_product.2 ⟨List.mem_finRange a, List.mem_finRange b⟩

/-- Like `cntL`, but carrying a state that is updated at every chosen element. -/
def cntS {β σ : Type} (upd : β → σ → σ) (Pb : σ → List β → Bool) : ℕ → List β → List β → σ → ℕ
  | 0, _, acc, s => if Pb s acc then 1 else 0
  | _ + 1, [], _, _ => 0
  | k + 1, x :: xs, acc, s =>
    cntS upd Pb (k + 1) xs acc s + cntS upd Pb k xs (x :: acc) (upd x s)

def stL {β σ : Type} (upd : β → σ → σ) (s0 : σ) : List β → σ
  | [] => s0
  | x :: l => upd x (stL upd s0 l)

theorem cntS_eq {β σ : Type} (upd : β → σ → σ) (s0 : σ) (Pb : σ → List β → Bool) (l : List β) :
    ∀ (k : ℕ) (acc : List β),
      cntS upd Pb k l acc (stL upd s0 acc) = cntL (fun a => Pb (stL upd s0 a) a) k l acc := by
  induction l with
  | nil =>
    intro k acc
    cases k <;> rfl
  | cons x xs ih =>
    intro k acc
    cases k with
    | zero => rfl
    | succ k =>
      have h1 := ih (k + 1) acc
      have h2 := ih k (x :: acc)
      show cntS upd Pb (k + 1) xs acc (stL upd s0 acc) +
          cntS upd Pb k xs (x :: acc) (stL upd s0 (x :: acc)) =
        cntL (fun a => Pb (stL upd s0 a) a) (k + 1) xs acc +
          cntL (fun a => Pb (stL upd s0 a) a) k xs (x :: acc)
      rw [h1, h2]

/-- State: bit masks of the non-zero rows, the non-zero columns and the diagonal ones. -/
def updM {j : ℕ} (p : Fin j × Fin j) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (Nat.lor (Nat.pow 2 p.1.val) s.1, Nat.lor (Nat.pow 2 p.2.val) s.2.1,
    if p.1.val = p.2.val then Nat.lor (Nat.pow 2 p.1.val) s.2.2 else s.2.2)

theorem stM_row {j : ℕ} (l : List (Fin j × Fin j)) (i : ℕ) :
    Nat.testBit (stL updM (0, 0, 0) l).1 i = l.any (fun p => decide (p.1.val = i)) := by
  induction l with
  | nil => simp [stL]
  | cons p l ih =>
    show Nat.testBit (2 ^ p.1.val ||| (stL updM (0, 0, 0) l).1) i = _
    rw [Nat.testBit_or, ih, Nat.testBit_two_pow, List.any_cons]

theorem stM_col {j : ℕ} (l : List (Fin j × Fin j)) (i : ℕ) :
    Nat.testBit (stL updM (0, 0, 0) l).2.1 i = l.any (fun p => decide (p.2.val = i)) := by
  induction l with
  | nil => simp [stL]
  | cons p l ih =>
    show Nat.testBit (2 ^ p.2.val ||| (stL updM (0, 0, 0) l).2.1) i = _
    rw [Nat.testBit_or, ih, Nat.testBit_two_pow, List.any_cons]

theorem stM_diag {j : ℕ} (l : List (Fin j × Fin j)) (i : ℕ) :
    Nat.testBit (stL updM (0, 0, 0) l).2.2 i =
      l.any (fun p => decide (p.1.val = i) && decide (p.2.val = i)) := by
  induction l with
  | nil => simp [stL]
  | cons p l ih =>
    rw [List.any_cons]
    by_cases h : p.1.val = p.2.val
    · have e : (stL updM (0, 0, 0) (p :: l)).2.2 =
          2 ^ p.1.val ||| (stL updM (0, 0, 0) l).2.2 := by
        show (if p.1.val = p.2.val then _ else _) = _
        rw [if_pos h]
        rfl
      rw [e, Nat.testBit_or, ih, Nat.testBit_two_pow, ← h, Bool.and_self]
    · have e : (stL updM (0, 0, 0) (p :: l)).2.2 = (stL updM (0, 0, 0) l).2.2 := by
        show (if p.1.val = p.2.val then _ else _) = _
        rw [if_neg h]
      have hf : (decide (p.1.val = i) && decide (p.2.val = i)) = false := by
        by_cases h1 : p.1.val = i
        · have h2 : ¬p.2.val = i := fun h2 => h (h1.trans h2.symm)
          simp [h2]
        · simp [h1]
      rw [e, ih, hf, Bool.false_or]

/-- An index with a non-zero row and a non-zero column is a diagonal one. -/
theorem idT_mid_diag {α : Type} {T : Finset (α × α)} (h : idT T) {c a b : α}
    (h1 : (c, a) ∈ T) (h2 : (a, b) ∈ T) : (a, a) ∈ T := by
  obtain ⟨l, x, y, z⟩ := idT_diag h (h.1 c a b h1 h2)
  have e : a = l := h.2.2 c b a l h1 h2 x z
  rw [e]
  exact y

/-- Cheap necessary test on the masks: rows AND columns = diagonal, rows OR columns = everything. -/
def fastB (j : ℕ) (s : ℕ × ℕ × ℕ) : Bool :=
  Nat.beq (Nat.land s.1 s.2.1) s.2.2 && Nat.beq (Nat.lor s.1 s.2.1) (Nat.sub (Nat.pow 2 j) 1)

theorem fastB_of_ok {j : ℕ} (l : List (Fin j × Fin j)) (h : idT l.toFinset)
    (ha : actT l.toFinset = Finset.univ) : fastB j (stL updM (0, 0, 0) l) = true := by
  unfold fastB
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit ((stL updM (0, 0, 0) l).1 &&& (stL updM (0, 0, 0) l).2.1) i = _
    rw [Nat.testBit_and, stM_row, stM_col, stM_diag, Bool.eq_iff_iff, Bool.and_eq_true,
      List.any_eq_true, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hp, h1⟩, ⟨⟨c, d⟩, hq, h2⟩⟩
      rw [decide_eq_true_eq] at h1 h2
      have h1' : a.val = i := h1
      have h2' : d.val = i := h2
      have had : a = d := Fin.ext (h1'.trans h2'.symm)
      subst had
      have hm := idT_mid_diag h (List.mem_toFinset.2 hq) (List.mem_toFinset.2 hp)
      refine ⟨(a, a), List.mem_toFinset.1 hm, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1', h1'⟩
    · rintro ⟨⟨a, b⟩, hp, h1⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      exact ⟨⟨(a, b), hp, decide_eq_true h1.1⟩, ⟨(a, b), hp, decide_eq_true h1.2⟩⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit ((stL updM (0, 0, 0) l).1 ||| (stL updM (0, 0, 0) l).2.1) i =
      Nat.testBit (2 ^ j - 1) i
    rw [Nat.testBit_or, stM_row, stM_col, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff,
      Bool.or_eq_true, List.any_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨⟨a, b⟩, hp, h1⟩ | ⟨⟨a, b⟩, hp, h1⟩)
      · rw [decide_eq_true_eq] at h1
        have h2 : a.val = i := h1
        rw [← h2]
        exact a.isLt
      · rw [decide_eq_true_eq] at h1
        have h2 : b.val = i := h1
        rw [← h2]
        exact b.isLt
    · intro hi
      rcases (actT_univ_iff l.toFinset).1 ha ⟨i, hi⟩ with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨(⟨i, hi⟩, b), List.mem_toFinset.1 hb, decide_eq_true rfl⟩
      · exact Or.inr ⟨(b, ⟨i, hi⟩), List.mem_toFinset.1 hb, decide_eq_true rfl⟩

def okS {j : ℕ} (s : ℕ × ℕ × ℕ) (l : List (Fin j × Fin j)) : Bool := fastB j s && okB l

theorem okS_iff {j : ℕ} (l : List (Fin j × Fin j)) :
    okS (stL updM (0, 0, 0) l) l = true ↔ (idT l.toFinset ∧ actT l.toFinset = Finset.univ) := by
  unfold okS
  rw [Bool.and_eq_true, okB_iff]
  exact ⟨fun h => h.2, fun h => ⟨fastB_of_ok l h.1 h.2, h⟩⟩

def cL (j k : ℕ) : ℕ := cntS updM okS k (cellsL j) [] (0, 0, 0)

/-- Step D (bridge): the kernel-friendly count equals `cF`. -/
theorem cF_eq_cL (j k : ℕ) : cF j k = cL j k := by
  classical
  unfold cF cL
  have h : cntS updM okS k (cellsL j) [] (0, 0, 0) =
      cntL (fun a : List (Fin j × Fin j) => okS (stL updM (0, 0, 0) a) a) k (cellsL j) [] :=
    cntS_eq updM (0, 0, 0) okS (cellsL j) k []
  rw [h, cntL_eq (fun T : Finset (Fin j × Fin j) => idT T ∧ actT T = Finset.univ)
    (fun a : List (Fin j × Fin j) => okS (stL updM (0, 0, 0) a) a) okS_iff
    (cellsL j) k [] (cellsL_nodup j), cellsL_toFinset]
  congr 1
  ext U
  rw [Finset.mem_filter, Finset.mem_filter, List.toFinset_nil, Finset.union_empty]

/-- Splitting the count by the first chosen element (used to cut the kernel computation into pieces). -/
def firstsL {β : Type} : List β → List (β × List β)
  | [] => []
  | x :: xs => (x, xs) :: firstsL xs

theorem cntS_split {β σ : Type} (upd : β → σ → σ) (Pb : σ → List β → Bool) (k : ℕ) (acc : List β)
    (s : σ) (l : List β) :
    cntS upd Pb (k + 1) l acc s =
      ((firstsL l).map (fun p => cntS upd Pb k p.2 (p.1 :: acc) (upd p.1 s))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show cntS upd Pb (k + 1) xs acc s + cntS upd Pb k xs (x :: acc) (upd x s) = _
    rw [ih]
    simp only [firstsL, List.map_cons, List.sum_cons]
    exact Nat.add_comm _ _

def cj (j a b : ℕ) (ha : a < j := by decide) (hb : b < j := by decide) : Fin j × Fin j :=
  (⟨a, ha⟩, ⟨b, hb⟩)

theorem cL_0_0 : cL 0 0 = 1 := by decide +kernel
theorem cL_0_1 : cL 0 1 = 0 := by decide +kernel
theorem cL_1_1 : cL 1 1 = 1 := by decide +kernel
theorem cL_0_2 : cL 0 2 = 0 := by decide +kernel
theorem cL_1_2 : cL 1 2 = 0 := by decide +kernel
theorem cL_2_2 : cL 2 2 = 5 := by decide +kernel
theorem cL_0_3 : cL 0 3 = 0 := by decide +kernel
theorem cL_1_3 : cL 1 3 = 0 := by decide +kernel
theorem cL_2_3 : cL 2 3 = 0 := by decide +kernel
theorem cL_3_3 : cL 3 3 = 19 := by decide +kernel
theorem cL_0_4 : cL 0 4 = 0 := by decide +kernel
theorem cL_1_4 : cL 1 4 = 0 := by decide +kernel
theorem cL_2_4 : cL 2 4 = 0 := by decide +kernel
theorem cL_3_4 : cL 3 4 = 12 := by decide +kernel
theorem cL_4_4 : cL 4 4 = 105 := by decide +kernel
theorem cL_0_5 : cL 0 5 = 0 := by decide +kernel
theorem cL_1_5 : cL 1 5 = 0 := by decide +kernel
theorem cL_2_5 : cL 2 5 = 0 := by decide +kernel
theorem cL_3_5 : cL 3 5 = 0 := by decide +kernel
theorem cL_4_5 : cL 4 5 = 96 := by decide +kernel
theorem pc_5_5_0 : cntS updM okS 4 [cj 5 0 1, cj 5 0 2, cj 5 0 3, cj 5 0 4, cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 0 0] (updM (cj 5 0 0) (0, 0, 0)) = 327 := by decide +kernel
theorem pc_5_5_1 : cntS updM okS 4 [cj 5 0 2, cj 5 0 3, cj 5 0 4, cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 0 1] (updM (cj 5 0 1) (0, 0, 0)) = 38 := by decide +kernel
theorem pc_5_5_2 : cntS updM okS 4 [cj 5 0 3, cj 5 0 4, cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 0 2] (updM (cj 5 0 2) (0, 0, 0)) = 38 := by decide +kernel
theorem pc_5_5_3 : cntS updM okS 4 [cj 5 0 4, cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 0 3] (updM (cj 5 0 3) (0, 0, 0)) = 38 := by decide +kernel
theorem pc_5_5_4 : cntS updM okS 4 [cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 0 4] (updM (cj 5 0 4) (0, 0, 0)) = 38 := by decide +kernel
theorem pc_5_5_5 : cntS updM okS 4 [cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 1 0] (updM (cj 5 1 0) (0, 0, 0)) = 38 := by decide +kernel
theorem pc_5_5_6 : cntS updM okS 4 [cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 1 1] (updM (cj 5 1 1) (0, 0, 0)) = 54 := by decide +kernel
theorem pc_5_5_7 : cntS updM okS 4 [cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 1 2] (updM (cj 5 1 2) (0, 0, 0)) = 6 := by decide +kernel
theorem pc_5_5_8 : cntS updM okS 4 [cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 1 3] (updM (cj 5 1 3) (0, 0, 0)) = 6 := by decide +kernel
theorem pc_5_5_9 : cntS updM okS 4 [cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 1 4] (updM (cj 5 1 4) (0, 0, 0)) = 6 := by decide +kernel
theorem pc_5_5_10 : cntS updM okS 4 [cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 2 0] (updM (cj 5 2 0) (0, 0, 0)) = 14 := by decide +kernel
theorem pc_5_5_11 : cntS updM okS 4 [cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 2 1] (updM (cj 5 2 1) (0, 0, 0)) = 6 := by decide +kernel
theorem pc_5_5_12 : cntS updM okS 4 [cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 2 2] (updM (cj 5 2 2) (0, 0, 0)) = 10 := by decide +kernel
theorem pc_5_5_13 : cntS updM okS 4 [cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 2 3] (updM (cj 5 2 3) (0, 0, 0)) = 1 := by decide +kernel
theorem pc_5_5_14 : cntS updM okS 4 [cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 2 4] (updM (cj 5 2 4) (0, 0, 0)) = 1 := by decide +kernel
theorem pc_5_5_15 : cntS updM okS 4 [cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 3 0] (updM (cj 5 3 0) (0, 0, 0)) = 5 := by decide +kernel
theorem pc_5_5_16 : cntS updM okS 4 [cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 3 1] (updM (cj 5 3 1) (0, 0, 0)) = 2 := by decide +kernel
theorem pc_5_5_17 : cntS updM okS 4 [cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 3 2] (updM (cj 5 3 2) (0, 0, 0)) = 1 := by decide +kernel
theorem pc_5_5_18 : cntS updM okS 4 [cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 3 3] (updM (cj 5 3 3) (0, 0, 0)) = 1 := by decide +kernel
theorem pc_5_5_19 : cntS updM okS 4 [cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 3 4] (updM (cj 5 3 4) (0, 0, 0)) = 0 := by decide +kernel
theorem pc_5_5_20 : cntS updM okS 4 [cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 4 0] (updM (cj 5 4 0) (0, 0, 0)) = 1 := by decide +kernel
theorem pc_5_5_21 : cntS updM okS 4 [cj 5 4 2, cj 5 4 3, cj 5 4 4] [cj 5 4 1] (updM (cj 5 4 1) (0, 0, 0)) = 0 := by decide +kernel
theorem pc_5_5_22 : cntS updM okS 4 [cj 5 4 3, cj 5 4 4] [cj 5 4 2] (updM (cj 5 4 2) (0, 0, 0)) = 0 := by decide +kernel
theorem pc_5_5_23 : cntS updM okS 4 [cj 5 4 4] [cj 5 4 3] (updM (cj 5 4 3) (0, 0, 0)) = 0 := by decide +kernel
theorem pc_5_5_24 : cntS updM okS 4 [] [cj 5 4 4] (updM (cj 5 4 4) (0, 0, 0)) = 0 := by decide +kernel
theorem cL_5_5 : cL 5 5 = 631 := by
  have h1 : cellsL 5 = [cj 5 0 0, cj 5 0 1, cj 5 0 2, cj 5 0 3, cj 5 0 4, cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] := by decide +kernel
  have h2 : cntS updM okS 5 [cj 5 0 0, cj 5 0 1, cj 5 0 2, cj 5 0 3, cj 5 0 4, cj 5 1 0, cj 5 1 1, cj 5 1 2, cj 5 1 3, cj 5 1 4, cj 5 2 0, cj 5 2 1, cj 5 2 2, cj 5 2 3, cj 5 2 4, cj 5 3 0, cj 5 3 1, cj 5 3 2, cj 5 3 3, cj 5 3 4, cj 5 4 0, cj 5 4 1, cj 5 4 2, cj 5 4 3, cj 5 4 4] [] (0, 0, 0) = 327 + (38 + (38 + (38 + (38 + (38 + (54 + (6 + (6 + (6 + (14 + (6 + (10 + (1 + (1 + (5 + (2 + (1 + (1 + (0 + (1 + (0 + (0 + (0 + (0 + 0)))))))))))))))))))))))) := by
    rw [cntS_split]
    simp only [firstsL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pc_5_5_0, pc_5_5_1, pc_5_5_2, pc_5_5_3, pc_5_5_4, pc_5_5_5, pc_5_5_6, pc_5_5_7, pc_5_5_8, pc_5_5_9, pc_5_5_10, pc_5_5_11, pc_5_5_12, pc_5_5_13, pc_5_5_14, pc_5_5_15, pc_5_5_16, pc_5_5_17, pc_5_5_18, pc_5_5_19, pc_5_5_20, pc_5_5_21, pc_5_5_22, pc_5_5_23, pc_5_5_24]
  unfold cL
  rw [h1, h2]

theorem ch3 (n : ℕ) : (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
    rw [h]
    push_cast
    rw [ih, Nat.cast_choose_two]
    ring

theorem ch4 (n : ℕ) : (n.choose 4 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1).choose 4 = n.choose 3 + n.choose 4 := Nat.choose_succ_succ' n 3
    rw [h]
    push_cast
    rw [ih, ch3]
    ring

theorem ch5 (n : ℕ) : (n.choose 5 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1).choose 5 = n.choose 4 + n.choose 5 := Nat.choose_succ_succ' n 4
    rw [h]
    push_cast
    rw [ih, ch4]
    ring

theorem m_row0 (n : ℕ) : m n 0 = n.choose 0 * 1 := by
  rw [m_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cF_eq_cL, cL_0_0, zero_add]

theorem m_row1 (n : ℕ) : m n 1 = n.choose 1 * 1 := by
  rw [m_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cF_eq_cL, cL_0_1, cL_1_1, mul_zero, zero_add, add_zero]

theorem m_row2 (n : ℕ) : m n 2 = n.choose 2 * 5 := by
  rw [m_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cF_eq_cL, cL_0_2, cL_1_2, cL_2_2, mul_zero, zero_add, add_zero]

theorem m_row3 (n : ℕ) : m n 3 = n.choose 3 * 19 := by
  rw [m_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cF_eq_cL, cL_0_3, cL_1_3, cL_2_3, cL_3_3, mul_zero, zero_add, add_zero]

theorem m_row4 (n : ℕ) : m n 4 = n.choose 3 * 12 + n.choose 4 * 105 := by
  rw [m_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cF_eq_cL, cL_0_4, cL_1_4, cL_2_4, cL_3_4, cL_4_4, mul_zero, zero_add, add_zero]

theorem m_row5 (n : ℕ) : m n 5 = n.choose 4 * 96 + n.choose 5 * 631 := by
  rw [m_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cF_eq_cL, cL_0_5, cL_1_5, cL_2_5, cL_3_5, cL_4_5, cL_5_5, mul_zero, zero_add, add_zero]

end A086922Corrected

open OMA.S_oeis_a086922 A086922Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a086922.main := by
  intro n _
  have e2 : (n.choose 2 : ℚ) = n * (n - 1) / 2 := Nat.cast_choose_two ℚ n
  have e3 := ch3 n
  have e4 := ch4 n
  have e5 := ch5 n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m_row0]; simp
  · rw [m_row1]; simp
  · rw [m_row2]; push_cast; rw [e2]; ring
  · rw [m_row3]; push_cast; rw [e3]; ring
  · rw [m_row4]; push_cast; rw [e3, e4]; ring
  · rw [m_row5]; push_cast; rw [e4, e5]; ring

