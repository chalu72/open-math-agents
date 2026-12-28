import OMAStatements.S_oeis_a267840

import Mathlib

/-!
# A267840: Kotesovec's recurrence, e.g.f. and asymptotic formula

Let w_c(n) = Σ over matchings A of n points of c^|A|; then w_c(n+2) = w_c(n+1) + c(n+1) w_c(n). Pairs of matchings whose
symmetric difference is a matching are pairs whose union is a matching, w_3(n) of them; hence 6 a(n) = w_3(n) − 3 w_1(n) + 2.
The recurrence follows by elimination. E.g.f.: F = exp(x + c x²/2) satisfies F′ = (1 + c x) F, the recurrence of w_c(n)/n!.
Asymptotic: w_1/w_3 ≤ (3/2)(2/3)^n; w_3(2N+p) = (2N+p)! (3/2)^N / N! · S_p(N) with S_p(N) = Σ_m μ^m/(2m+p)! · Π_{i<m} (1 − i/N),
μ = 2N/3; the product is squeezed between explicit exponentials, compared termwise with the cosh / sinh series, giving
S_p / A_p → e^(−1/12); Stirling's formula finishes, separately for even and odd n.
-/

namespace OeisA267840Corrected
open OMA.S_oeis_a267840

theorem p509_mem (n : ℕ) (A : Finset (Finset (Fin n))) :
    A ∈ matchings n ↔ (∀ e ∈ A, e.card = 2) ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f := by
  unfold matchings
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => (Finset.mem_powersetCard.mp (h1 he)).2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h1 e he⟩, h2⟩

noncomputable def p509_M {α : Type} [DecidableEq α] (s : Finset α) : Finset (Finset (Finset α)) :=
  @Finset.filter _ (fun A => ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f) (Classical.decPred _)
    (s.powersetCard 2).powerset

theorem p509_memM {α : Type} [DecidableEq α] (s : Finset α) (A : Finset (Finset α)) :
    A ∈ p509_M s ↔ (∀ e ∈ A, e ⊆ s ∧ e.card = 2) ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f := by
  unfold p509_M
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans ?_
  rw [Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => Finset.mem_powersetCard.mp (h1 he), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => Finset.mem_powersetCard.mpr (h1 e he), h2⟩

noncomputable def p509_W {α : Type} [DecidableEq α] (c : ℕ) (s : Finset α) : ℕ :=
  ∑ A ∈ p509_M s, c ^ A.card

theorem p509_pair {α : Type} [DecidableEq α] (e : Finset α) (v : α) (h2 : e.card = 2) (hv : v ∈ e) :
    ∃ u, u ≠ v ∧ e = {u, v} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
  rcases Finset.mem_insert.mp hv with h | h
  · exact ⟨y, fun hy => hxy (hy.trans h).symm, by rw [h]; exact Finset.pair_comm _ _⟩
  · have h' := Finset.mem_singleton.mp h
    exact ⟨x, fun hx => hxy (hx.trans h'), by rw [h']⟩

theorem p509_Wstep {α : Type} [DecidableEq α] (c : ℕ) (s : Finset α) (v : α) (hv : v ∉ s) :
    p509_W c (insert v s) = p509_W c s + c * ∑ u ∈ s, p509_W c (s.erase u) := by
  classical
  unfold p509_W
  rw [← Finset.sum_filter_add_sum_filter_not (p509_M (insert v s)) (fun A => ∀ e ∈ A, v ∉ e)]
  have key : ∀ x ∈ s.sigma (fun u => p509_M (s.erase u)),
      x.1 ∈ s ∧ x.1 ≠ v ∧ (∀ f ∈ x.2, f ⊆ s.erase x.1 ∧ f.card = 2) ∧
      (∀ e ∈ x.2, ∀ f ∈ x.2, e ≠ f → Disjoint e f) ∧ (∀ f ∈ x.2, v ∉ f) ∧
      (∀ f ∈ x.2, Disjoint ({x.1, v} : Finset α) f) := by
    intro x hx
    obtain ⟨hu, hA⟩ := Finset.mem_sigma.mp hx
    obtain ⟨h1, h2⟩ := (p509_memM _ _).mp hA
    have hvf : ∀ f ∈ x.2, v ∉ f := fun f hf hvf => hv (Finset.mem_of_mem_erase ((h1 f hf).1 hvf))
    refine ⟨hu, fun h => hv (h ▸ hu), h1, h2, hvf, ?_⟩
    intro f hf
    rw [Finset.disjoint_left]
    intro z hz hzf
    rcases Finset.mem_insert.mp hz with h | h
    · exact Finset.notMem_erase x.1 s (h ▸ (h1 f hf).1 hzf)
    · exact hvf f hf (Finset.mem_singleton.mp h ▸ hzf)
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext A
    rw [Finset.mem_filter, p509_memM, p509_memM]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun e he => ⟨(Finset.subset_insert_iff_of_notMem (h3 e he)).mp (h1 e he).1, (h1 e he).2⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e he => ⟨(h1 e he).1.trans (Finset.subset_insert v s), (h1 e he).2⟩, h2⟩,
        fun e he hve => hv ((h1 e he).1 hve)⟩
  · rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    apply Finset.sum_bij (fun x _ => insert {x.1, v} x.2)
    · intro x hx
      obtain ⟨hu, huv, h1, h2, hvf, hd⟩ := key x hx
      rw [Finset.mem_filter, p509_memM]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with h | h
        · rw [h]
          refine ⟨?_, Finset.card_pair huv⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with h' | h'
          · rw [h']; exact Finset.mem_insert_of_mem hu
          · rw [Finset.mem_singleton.mp h']; exact Finset.mem_insert_self v s
        · exact ⟨(h1 e h).1.trans ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _)), (h1 e h).2⟩
      · intro e he f hf hef
        rcases Finset.mem_insert.mp he with h | h <;> rcases Finset.mem_insert.mp hf with h' | h'
        · exact absurd (h.trans h'.symm) hef
        · rw [h]; exact hd f h'
        · rw [h']; exact (hd e h).symm
        · exact h2 e h f h' hef
      · intro h
        exact h {x.1, v} (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    · intro x hx y hy hxy
      obtain ⟨hu, huv, h1, h2, hvf, hd⟩ := key x hx
      obtain ⟨hu', huv', h1', h2', hvf', hd'⟩ := key y hy
      have hvx : v ∈ ({x.1, v} : Finset α) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hvy : v ∈ ({y.1, v} : Finset α) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hxn : ({x.1, v} : Finset α) ∉ x.2 := fun h => hvf _ h hvx
      have hyn : ({y.1, v} : Finset α) ∉ y.2 := fun h => hvf' _ h hvy
      have hm : ({x.1, v} : Finset α) ∈ insert {y.1, v} y.2 := by
        rw [← hxy]; exact Finset.mem_insert_self _ _
      have he : ({x.1, v} : Finset α) = {y.1, v} := by
        rcases Finset.mem_insert.mp hm with h | h
        · exact h
        · exact absurd hvx (hvf' _ h)
      have h1e : x.1 = y.1 := by
        have : x.1 ∈ ({y.1, v} : Finset α) := he ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) huv
      have h2e : x.2 = y.2 := by
        rw [← Finset.erase_insert hxn, ← Finset.erase_insert hyn, hxy, he]
      rcases x with ⟨u, A⟩
      rcases y with ⟨u', B⟩
      simp only at h1e h2e
      subst h1e
      subst h2e
      rfl
    · intro A hA
      rw [Finset.mem_filter, p509_memM] at hA
      obtain ⟨⟨h1, h2⟩, h3⟩ := hA
      obtain ⟨e, he, hve⟩ : ∃ e ∈ A, v ∈ e := by
        by_contra hc
        exact h3 (fun e he hve => hc ⟨e, he, hve⟩)
      obtain ⟨u, huv, rfl⟩ := p509_pair e v (h1 e he).2 hve
      have hu : u ∈ s := Finset.mem_of_mem_insert_of_ne ((h1 _ he).1 (Finset.mem_insert_self _ _)) huv
      refine ⟨⟨u, A.erase {u, v}⟩, Finset.mem_sigma.mpr ⟨hu, (p509_memM _ _).mpr ⟨?_, ?_⟩⟩,
        Finset.insert_erase he⟩
      · intro f hf
        have hfA := Finset.mem_of_mem_erase hf
        have hd := Finset.disjoint_left.mp (h2 f hfA _ he (Finset.ne_of_mem_erase hf))
        refine ⟨?_, (h1 f hfA).2⟩
        intro z hz
        have hzn := hd hz
        refine Finset.mem_erase.mpr ⟨fun h => hzn (h ▸ Finset.mem_insert_self _ _), ?_⟩
        refine Finset.mem_of_mem_insert_of_ne ((h1 f hfA).1 hz) ?_
        exact fun h => hzn (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      · intro e' he' f hf hef
        exact h2 e' (Finset.mem_of_mem_erase he') f (Finset.mem_of_mem_erase hf) hef
    · intro x hx
      obtain ⟨hu, huv, h1, h2, hvf, hd⟩ := key x hx
      have hxn : ({x.1, v} : Finset α) ∉ x.2 :=
        fun h => hvf _ h (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rw [Finset.card_insert_of_notMem hxn, pow_succ, mul_comm]

def p509_w (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => p509_w c (n + 1) + c * (n + 1) * p509_w c n

theorem p509_Wcard {α : Type} [DecidableEq α] (c m : ℕ) :
    ∀ s : Finset α, s.card = m → p509_W c s = p509_w c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs
    rcases m with _ | m
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs0
      have hM : p509_M (∅ : Finset α) = {∅} := by
        ext A
        rw [p509_memM, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, -⟩
          apply Finset.eq_empty_of_forall_notMem
          intro e he
          have h := h1 e he
          rw [Finset.subset_empty.mp h.1, Finset.card_empty] at h
          exact absurd h.2 (by decide)
        · intro h
          rw [h]
          exact ⟨fun e he => absurd he (Finset.notMem_empty e), fun e he => absurd he (Finset.notMem_empty e)⟩
      unfold p509_W
      rw [hM, Finset.sum_singleton, Finset.card_empty, pow_zero]
      rfl
    · obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      have hs' : (s.erase v).card = m := by rw [Finset.card_erase_of_mem hv]; omega
      rw [← Finset.insert_erase hv, p509_Wstep c _ v (Finset.notMem_erase v s), ih m (by omega) _ hs']
      rcases m with _ | m
      · rw [Finset.card_eq_zero.mp hs', Finset.sum_empty]
        rfl
      · rw [Finset.sum_congr rfl (fun u hu => ih m (by omega) _
          (by rw [Finset.card_erase_of_mem hu]; omega)), Finset.sum_const, hs', smul_eq_mul]
        show _ = p509_w c (m + 1) + c * (m + 1) * p509_w c m
        ring

theorem p509_es {β : Type} [DecidableEq β] (B : Finset β) : symmDiff (∅ : Finset β) B = B :=
  bot_symmDiff B

theorem p509_se {β : Type} [DecidableEq β] (B : Finset β) : symmDiff B (∅ : Finset β) = B :=
  symmDiff_bot B

theorem p509_ss {β : Type} [DecidableEq β] (B : Finset β) : symmDiff B B = (∅ : Finset β) :=
  symmDiff_self B

theorem p509_sub (n : ℕ) {A U : Finset (Finset (Fin n))} (hU : U ∈ matchings n) (h : A ⊆ U) :
    A ∈ matchings n := by
  rw [p509_mem] at hU ⊢
  exact ⟨fun e he => hU.1 e (h he), fun e he f hf hef => hU.2 e (h he) f (h hf) hef⟩

theorem p509_empty (n : ℕ) : (∅ : Finset (Finset (Fin n))) ∈ matchings n := by
  rw [p509_mem]
  exact ⟨fun e he => absurd he (Finset.notMem_empty e), fun e he => absurd he (Finset.notMem_empty e)⟩

theorem p509_union (n : ℕ) {A B : Finset (Finset (Fin n))} (hA : A ∈ matchings n)
    (hB : B ∈ matchings n) (hAB : symmDiff A B ∈ matchings n) : A ∪ B ∈ matchings n := by
  rw [p509_mem] at hA hB hAB ⊢
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_⟩
  · rcases Finset.mem_union.mp he with h | h
    · exact hA.1 e h
    · exact hB.1 e h
  · rw [Finset.mem_union] at he hf
    by_cases h1 : e ∈ A ∧ f ∈ A
    · exact hA.2 e h1.1 f h1.2 hef
    · by_cases h2 : e ∈ B ∧ f ∈ B
      · exact hB.2 e h2.1 f h2.2 hef
      · have he' : e ∈ symmDiff A B := by rw [Finset.mem_symmDiff]; tauto
        have hf' : f ∈ symmDiff A B := by rw [Finset.mem_symmDiff]; tauto
        exact hAB.2 e he' f hf' hef

theorem p509_cov {β : Type} [DecidableEq β] (U : Finset β) :
    ((U.powerset ×ˢ U.powerset).filter (fun p => p.1 ∪ p.2 = U)).card = 3 ^ U.card := by
  rw [Finset.card_filter, Finset.sum_product]
  have h : ∀ A ∈ U.powerset, (∑ B ∈ U.powerset, if A ∪ B = U then 1 else 0)
      = 2 ^ A.card * 1 ^ (U.card - A.card) := by
    intro A hA
    have hA' : A ⊆ U := Finset.mem_powerset.mp hA
    rw [← Finset.card_filter]
    have h1 : U.powerset.filter (fun B => A ∪ B = U) = Finset.Icc (U \ A) U := by
      ext B
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
      constructor
      · rintro ⟨hB, h⟩
        refine ⟨?_, hB⟩
        intro x hx
        obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
        rw [← h] at hxU
        exact (Finset.mem_union.mp hxU).resolve_left hxA
      · rintro ⟨h1, h2⟩
        refine ⟨h2, Finset.Subset.antisymm (Finset.union_subset hA' h2) ?_⟩
        intro x hx
        by_cases hxA : x ∈ A
        · exact Finset.mem_union_left _ hxA
        · exact Finset.mem_union_right _ (h1 (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
    rw [h1, Finset.card_Icc_finset Finset.sdiff_subset, Finset.card_sdiff_of_subset hA', one_pow, mul_one]
    congr 1
    have := Finset.card_le_card hA'
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_pow_mul_eq_add_pow]

def p509_P (n : ℕ) : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :=
  ((matchings n) ×ˢ (matchings n)).filter (fun p => symmDiff p.1 p.2 ∈ matchings n)

theorem p509_memP (n : ℕ) (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :
    p ∈ p509_P n ↔ p.1 ∈ matchings n ∧ p.2 ∈ matchings n ∧ symmDiff p.1 p.2 ∈ matchings n := by
  unfold p509_P
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

theorem p509_matchM (n : ℕ) : matchings n = p509_M (Finset.univ : Finset (Fin n)) := by
  ext A
  rw [p509_mem, p509_memM]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => ⟨Finset.subset_univ e, h1 e he⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he => (h1 e he).2, h2⟩

theorem p509_cardM (n : ℕ) : (matchings n).card = p509_w 1 n := by
  have h := p509_Wcard 1 n (Finset.univ : Finset (Fin n)) (Finset.card_fin n)
  unfold p509_W at h
  rw [← p509_matchM] at h
  simp only [one_pow, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

theorem p509_cardP (n : ℕ) : (p509_P n).card = p509_w 3 n := by
  have H : Set.MapsTo (fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) => p.1 ∪ p.2)
      (p509_P n : Set _) (matchings n : Set _) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (p509_memP n p).mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (p509_union n h1 h2 h3)
  rw [Finset.card_eq_sum_card_fiberwise H]
  have hf : ∀ U ∈ matchings n, ((p509_P n).filter (fun p => p.1 ∪ p.2 = U)).card = 3 ^ U.card := by
    intro U hU
    rw [← p509_cov U]
    congr 1
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, p509_memP, Finset.mem_product, Finset.mem_powerset,
      Finset.mem_powerset]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨⟨h ▸ Finset.subset_union_left, h ▸ Finset.subset_union_right⟩, h⟩
    · rintro ⟨⟨hA, hB⟩, h⟩
      refine ⟨⟨p509_sub n hU hA, p509_sub n hU hB, p509_sub n hU ?_⟩, h⟩
      intro e he
      rcases Finset.mem_symmDiff.mp he with h' | h'
      · exact hA h'.1
      · exact hB h'.1
  rw [Finset.sum_congr rfl hf]
  have h := p509_Wcard 3 n (Finset.univ : Finset (Fin n)) (Finset.card_fin n)
  unfold p509_W at h
  rw [← p509_matchM] at h
  exact h

def p509_Q (n : ℕ) : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :=
  (((p509_P n).filter (fun p => ¬ p.1 = ∅)).filter (fun p => ¬ p.2 = ∅)).filter (fun p => ¬ p.1 = p.2)

theorem p509_memQ (n : ℕ) (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :
    p ∈ p509_Q n ↔ (p.1 ∈ matchings n ∧ p.2 ∈ matchings n ∧ symmDiff p.1 p.2 ∈ matchings n) ∧
      p.1 ≠ ∅ ∧ p.2 ≠ ∅ ∧ p.1 ≠ p.2 := by
  unfold p509_Q
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, p509_memP, and_assoc, and_assoc]

theorem p509_cardQ (n : ℕ) :
    (p509_P n).card = (matchings n).card + ((matchings n).card - 1) + ((matchings n).card - 1)
      + (p509_Q n).card := by
  have e1 : ((p509_P n).filter (fun p => p.1 = ∅)).card = (matchings n).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      exact ((p509_memP n p).mp (Finset.mem_filter.mp hp).1).2.1
    · intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
    · intro B hB
      have h : symmDiff (∅ : Finset (Finset (Fin n))) B ∈ matchings n := by rw [p509_es]; exact hB
      exact ⟨(∅, B), Finset.mem_filter.mpr ⟨(p509_memP n _).mpr ⟨p509_empty n, hB, h⟩, rfl⟩, rfl⟩
  have e2 : (((p509_P n).filter (fun p => ¬ p.1 = ∅)).filter (fun p => p.2 = ∅)).card
      = ((matchings n).erase ∅).card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_erase.mpr ⟨h1.2, ((p509_memP n p).mp h1.1).1⟩
    · intro p hp q hq h
      exact Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    · intro A hA
      obtain ⟨hA0, hAM⟩ := Finset.mem_erase.mp hA
      have h : symmDiff A (∅ : Finset (Finset (Fin n))) ∈ matchings n := by rw [p509_se]; exact hAM
      exact ⟨(A, ∅), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(p509_memP n _).mpr ⟨hAM, p509_empty n, h⟩, hA0⟩, rfl⟩, rfl⟩
  have e3 : ((((p509_P n).filter (fun p => ¬ p.1 = ∅)).filter (fun p => ¬ p.2 = ∅)).filter
      (fun p => p.1 = p.2)).card = ((matchings n).erase ∅).card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact Finset.mem_erase.mpr ⟨h1.2, ((p509_memP n p).mp h1.1).1⟩
    · intro p hp q hq h
      exact Prod.ext h (((Finset.mem_filter.mp hp).2.symm.trans h).trans (Finset.mem_filter.mp hq).2)
    · intro A hA
      obtain ⟨hA0, hAM⟩ := Finset.mem_erase.mp hA
      have h : symmDiff A A ∈ matchings n := by rw [p509_ss]; exact p509_empty n
      exact ⟨(A, A), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(p509_memP n _).mpr ⟨hAM, hAM, h⟩, hA0⟩, hA0⟩, rfl⟩, rfl⟩
  have c1 := Finset.card_filter_add_card_filter_not (s := p509_P n) (fun p => p.1 = ∅)
  have c2 := Finset.card_filter_add_card_filter_not
    (s := (p509_P n).filter (fun p => ¬ p.1 = ∅)) (fun p => p.2 = ∅)
  have c3 := Finset.card_filter_add_card_filter_not
    (s := ((p509_P n).filter (fun p => ¬ p.1 = ∅)).filter (fun p => ¬ p.2 = ∅)) (fun p => p.1 = p.2)
  rw [e1] at c1
  rw [e2] at c2
  rw [e3] at c3
  rw [Finset.card_erase_of_mem (p509_empty n)] at c2 c3
  unfold p509_Q
  omega

theorem p509_card4 {β : Type} [DecidableEq β] (A B : Finset β) (hA : A ≠ ∅) (hB : B ≠ ∅) (hAB : A ≠ B) :
    ({∅, A, B, symmDiff A B} : Finset (Finset β)).card = 4 := by
  have hC0 : symmDiff A B ≠ ∅ := fun h => hAB (symmDiff_eq_bot.mp h)
  have hCA : symmDiff A B ≠ A := fun h => hB (symmDiff_eq_left.mp h)
  have hCB : symmDiff A B ≠ B := fun h => hA (symmDiff_eq_right.mp h)
  have h3 : B ∉ ({symmDiff A B} : Finset (Finset β)) := fun h => hCB (Finset.mem_singleton.mp h).symm
  have h2 : A ∉ ({B, symmDiff A B} : Finset (Finset β)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hAB h
    · exact hCA (Finset.mem_singleton.mp h).symm
  have h1 : (∅ : Finset β) ∉ ({A, B, symmDiff A B} : Finset (Finset β)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hA h.symm
    · rcases Finset.mem_insert.mp h with h | h
      · exact hB h.symm
      · exact hC0 (Finset.mem_singleton.mp h).symm
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3,
    Finset.card_singleton]

theorem p509_closed {β : Type} [DecidableEq β] (A B : Finset β) :
    ∀ X ∈ ({∅, A, B, symmDiff A B} : Finset (Finset β)),
      ∀ Y ∈ ({∅, A, B, symmDiff A B} : Finset (Finset β)),
        symmDiff X Y ∈ ({∅, A, B, symmDiff A B} : Finset (Finset β)) := by
  intro X hX Y hY
  simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
  rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
  all_goals first
    | (left; ext x; simp only [Finset.mem_symmDiff, Finset.notMem_empty]; tauto)
    | (right; left; ext x; simp only [Finset.mem_symmDiff, Finset.notMem_empty]; tauto)
    | (right; right; left; ext x; simp only [Finset.mem_symmDiff, Finset.notMem_empty]; tauto)
    | (right; right; right; ext x; simp only [Finset.mem_symmDiff, Finset.notMem_empty] <;> tauto)

theorem p509_Seq {β : Type} [DecidableEq β] (S : Finset (Finset β)) (A B : Finset β)
    (h4 : S.card = 4) (h0 : ∅ ∈ S) (hcl : ∀ X ∈ S, ∀ Y ∈ S, symmDiff X Y ∈ S)
    (hAS : A ∈ S) (hBS : B ∈ S) (hA : A ≠ ∅) (hB : B ≠ ∅) (hAB : A ≠ B) :
    S = {∅, A, B, symmDiff A B} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with h | h | h | h
    · rw [h]; exact h0
    · rw [h]; exact hAS
    · rw [h]; exact hBS
    · rw [h]; exact hcl A hAS B hBS
  · rw [h4, p509_card4 A B hA hB hAB]

theorem p509_sixT (n : ℕ) (T : Finset (Finset (Finset (Finset (Fin n)))))
    (hT : ∀ S ∈ T, (S ⊆ matchings n ∧ S.card = 4) ∧ ∅ ∈ S ∧ ∀ A ∈ S, ∀ B ∈ S, symmDiff A B ∈ S)
    (hT' : ∀ S, ((S ⊆ matchings n ∧ S.card = 4) ∧ ∅ ∈ S ∧ ∀ A ∈ S, ∀ B ∈ S, symmDiff A B ∈ S) → S ∈ T) :
    6 * T.card = (p509_Q n).card := by
  have h6 : ∀ S ∈ T, ((S.erase ∅).offDiag).card = 6 := by
    intro S hS
    obtain ⟨⟨-, h4⟩, h0, -⟩ := hT S hS
    rw [Finset.offDiag_card, Finset.card_erase_of_mem h0, h4]
  have hsig : (T.sigma (fun S => (S.erase ∅).offDiag)).card = 6 * T.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsig]
  have key : ∀ x ∈ T.sigma (fun S => (S.erase ∅).offDiag),
      x.2 ∈ p509_Q n ∧ x.1 = {∅, x.2.1, x.2.2, symmDiff x.2.1 x.2.2} := by
    intro x hx
    obtain ⟨hS, hp⟩ := Finset.mem_sigma.mp hx
    obtain ⟨⟨hsub, h4⟩, h0, hcl⟩ := hT x.1 hS
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hA0, hAS⟩ := Finset.mem_erase.mp hA
    obtain ⟨hB0, hBS⟩ := Finset.mem_erase.mp hB
    exact ⟨(p509_memQ n x.2).mpr ⟨⟨hsub hAS, hsub hBS, hsub (hcl _ hAS _ hBS)⟩, hA0, hB0, hAB⟩,
      p509_Seq x.1 x.2.1 x.2.2 h4 h0 hcl hAS hBS hA0 hB0 hAB⟩
  apply Finset.card_bij (fun x _ => x.2)
  · intro x hx
    exact (key x hx).1
  · intro x hx y hy h
    have h1 := (key x hx).2
    have h2 := (key y hy).2
    rcases x with ⟨S, p⟩
    rcases y with ⟨S', q⟩
    simp only at h h1 h2
    subst h
    rw [← h2] at h1
    subst h1
    rfl
  · intro p hp
    obtain ⟨⟨hAM, hBM, hCM⟩, hA0, hB0, hAB⟩ := (p509_memQ n p).mp hp
    refine ⟨⟨{∅, p.1, p.2, symmDiff p.1 p.2}, p⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · refine hT' _ ⟨⟨?_, p509_card4 _ _ hA0 hB0 hAB⟩, Finset.mem_insert_self _ _, p509_closed p.1 p.2⟩
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with h | h | h | h
      · rw [h]; exact p509_empty n
      · rw [h]; exact hAM
      · rw [h]; exact hBM
      · rw [h]; exact hCM
    · refine Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨hA0, ?_⟩, Finset.mem_erase.mpr ⟨hB0, ?_⟩, hAB⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem p509_sixQ (n : ℕ) : 6 * a n = (p509_Q n).card := by
  unfold a
  apply p509_sixT
  · intro S hS
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
    exact ⟨Finset.mem_powersetCard.mp h1, h2⟩
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hS.1, hS.2⟩

theorem p509_six (n : ℕ) : 6 * (a n : ℤ) = (p509_w 3 n : ℤ) - 3 * (p509_w 1 n : ℤ) + 2 := by
  have h1 := p509_sixQ n
  have h2 := p509_cardQ n
  have h3 : 1 ≤ (matchings n).card := Finset.card_pos.mpr ⟨∅, p509_empty n⟩
  rw [p509_cardP, p509_cardM] at h2
  rw [p509_cardM] at h3
  omega

theorem p509_wrec (c k : ℕ) :
    (p509_w c (k + 2) : ℤ) = p509_w c (k + 1) + c * (k + 1) * p509_w c k := by
  rw [p509_w]
  push_cast
  ring

theorem p509_rec (n : ℕ) (hn : 6 ≤ n) :
    ((n : ℤ) - 4) * ((n : ℤ) - 2) * (a n : ℤ) =
      3 * ((n : ℤ) ^ 2 - 5 * n + 5) * (a (n - 1) : ℤ)
      + ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 27 * n + 41) * (a (n - 2) : ℤ)
      - ((n : ℤ) - 2) * ((n : ℤ) - 1) * (8 * (n : ℤ) - 29) * (a (n - 3) : ℤ)
      - ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((n : ℤ) - 1) * (3 * (n : ℤ) - 16) * (a (n - 4) : ℤ)
      + 3 * ((n : ℤ) - 4) * ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((n : ℤ) - 1) * (a (n - 5) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have s1 : m + 6 - 1 = m + 5 := rfl
  have s2 : m + 6 - 2 = m + 4 := rfl
  have s3 : m + 6 - 3 = m + 3 := rfl
  have s4 : m + 6 - 4 = m + 2 := rfl
  have s5 : m + 6 - 5 = m + 1 := rfl
  rw [s1, s2, s3, s4, s5]
  have h6 := p509_six (m + 6)
  have h5 := p509_six (m + 5)
  have h4 := p509_six (m + 4)
  have h3 := p509_six (m + 3)
  have h2 := p509_six (m + 2)
  have h1 := p509_six (m + 1)
  have E6 : ((p509_w 3 (m + 6) : ℕ) : ℤ)
      = p509_w 3 (m + 5) + 3 * ((m : ℤ) + 5) * p509_w 3 (m + 4) := by
    have h : ((p509_w 3 (m + 6) : ℕ) : ℤ) = p509_w 3 (m + 5)
        + (3 : ℕ) * (((m + 4 : ℕ) : ℤ) + 1) * p509_w 3 (m + 4) := p509_wrec 3 (m + 4)
    push_cast at h
    linear_combination h
  have E5 : ((p509_w 3 (m + 5) : ℕ) : ℤ)
      = p509_w 3 (m + 4) + 3 * ((m : ℤ) + 4) * p509_w 3 (m + 3) := by
    have h : ((p509_w 3 (m + 5) : ℕ) : ℤ) = p509_w 3 (m + 4)
        + (3 : ℕ) * (((m + 3 : ℕ) : ℤ) + 1) * p509_w 3 (m + 3) := p509_wrec 3 (m + 3)
    push_cast at h
    linear_combination h
  have E4 : ((p509_w 3 (m + 4) : ℕ) : ℤ)
      = p509_w 3 (m + 3) + 3 * ((m : ℤ) + 3) * p509_w 3 (m + 2) := by
    have h : ((p509_w 3 (m + 4) : ℕ) : ℤ) = p509_w 3 (m + 3)
        + (3 : ℕ) * (((m + 2 : ℕ) : ℤ) + 1) * p509_w 3 (m + 2) := p509_wrec 3 (m + 2)
    push_cast at h
    linear_combination h
  have E3 : ((p509_w 3 (m + 3) : ℕ) : ℤ)
      = p509_w 3 (m + 2) + 3 * ((m : ℤ) + 2) * p509_w 3 (m + 1) := by
    have h : ((p509_w 3 (m + 3) : ℕ) : ℤ) = p509_w 3 (m + 2)
        + (3 : ℕ) * (((m + 1 : ℕ) : ℤ) + 1) * p509_w 3 (m + 1) := p509_wrec 3 (m + 1)
    push_cast at h
    linear_combination h
  have F6 : ((p509_w 1 (m + 6) : ℕ) : ℤ)
      = p509_w 1 (m + 5) + 1 * ((m : ℤ) + 5) * p509_w 1 (m + 4) := by
    have h : ((p509_w 1 (m + 6) : ℕ) : ℤ) = p509_w 1 (m + 5)
        + (1 : ℕ) * (((m + 4 : ℕ) : ℤ) + 1) * p509_w 1 (m + 4) := p509_wrec 1 (m + 4)
    push_cast at h
    linear_combination h
  have F5 : ((p509_w 1 (m + 5) : ℕ) : ℤ)
      = p509_w 1 (m + 4) + 1 * ((m : ℤ) + 4) * p509_w 1 (m + 3) := by
    have h : ((p509_w 1 (m + 5) : ℕ) : ℤ) = p509_w 1 (m + 4)
        + (1 : ℕ) * (((m + 3 : ℕ) : ℤ) + 1) * p509_w 1 (m + 3) := p509_wrec 1 (m + 3)
    push_cast at h
    linear_combination h
  have F4 : ((p509_w 1 (m + 4) : ℕ) : ℤ)
      = p509_w 1 (m + 3) + 1 * ((m : ℤ) + 3) * p509_w 1 (m + 2) := by
    have h : ((p509_w 1 (m + 4) : ℕ) : ℤ) = p509_w 1 (m + 3)
        + (1 : ℕ) * (((m + 2 : ℕ) : ℤ) + 1) * p509_w 1 (m + 2) := p509_wrec 1 (m + 2)
    push_cast at h
    linear_combination h
  have F3 : ((p509_w 1 (m + 3) : ℕ) : ℤ)
      = p509_w 1 (m + 2) + 1 * ((m : ℤ) + 2) * p509_w 1 (m + 1) := by
    have h : ((p509_w 1 (m + 3) : ℕ) : ℤ) = p509_w 1 (m + 2)
        + (1 : ℕ) * (((m + 1 : ℕ) : ℤ) + 1) * p509_w 1 (m + 1) := p509_wrec 1 (m + 1)
    push_cast at h
    linear_combination h
  simp only [E6, E5, E4, E3, F6, F5, F4, F3] at h6 h5 h4 h3
  push_cast
  apply mul_left_cancel₀ (show (6 : ℤ) ≠ 0 by norm_num)
  linear_combination (((m : ℤ) + 6 - 4) * ((m : ℤ) + 6 - 2)) * h6
    - (3 * (((m : ℤ) + 6) ^ 2 - 5 * ((m : ℤ) + 6) + 5)) * h5
    - (((m : ℤ) + 6 - 1) * (4 * ((m : ℤ) + 6) ^ 2 - 27 * ((m : ℤ) + 6) + 41)) * h4
    + (((m : ℤ) + 6 - 2) * ((m : ℤ) + 6 - 1) * (8 * ((m : ℤ) + 6) - 29)) * h3
    + (((m : ℤ) + 6 - 3) * ((m : ℤ) + 6 - 2) * ((m : ℤ) + 6 - 1) * (3 * ((m : ℤ) + 6) - 16)) * h2
    - (3 * ((m : ℤ) + 6 - 4) * ((m : ℤ) + 6 - 3) * ((m : ℤ) + 6 - 2) * ((m : ℤ) + 6 - 1)) * h1

theorem p509_egf (c : ℕ) (g : PowerSeries ℚ) (hg0 : PowerSeries.constantCoeff g = 0)
    (hg' : PowerSeries.derivative ℚ g = 1 + PowerSeries.C (c : ℚ) * PowerSeries.X) :
    (PowerSeries.exp ℚ).subst g
      = PowerSeries.mk (fun n : ℕ => (p509_w c n : ℚ) / (n.factorial : ℚ)) := by
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hd : PowerSeries.derivative ℚ ((PowerSeries.exp ℚ).subst g)
      = (PowerSeries.exp ℚ).subst g + PowerSeries.C (c : ℚ) * ((PowerSeries.exp ℚ).subst g * PowerSeries.X) := by
    rw [PowerSeries.derivative_subst hg, PowerSeries.derivative_exp, hg']
    ring
  have h0 : PowerSeries.coeff 0 ((PowerSeries.exp ℚ).subst g) = 1 := by
    have e : PowerSeries.exp ℚ = 1 + (PowerSeries.exp ℚ - 1) := by ring
    have h1 : (1 : PowerSeries ℚ).subst g = 1 := by
      rw [← PowerSeries.coe_substAlgHom hg]
      exact map_one _
    have h2 : PowerSeries.constantCoeff ((PowerSeries.exp ℚ - 1).subst g) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hg0 _
        (by rw [map_sub, PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_one, sub_self])
    rw [e, PowerSeries.subst_add hg, h1, map_add, PowerSeries.coeff_zero_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h2, add_zero]
  have h1 : PowerSeries.coeff 1 ((PowerSeries.exp ℚ).subst g) = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hd
    rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X, h0] at h
    norm_num at h
    exact h
  have hs : ∀ n : ℕ, PowerSeries.coeff (n + 2) ((PowerSeries.exp ℚ).subst g) * ((n : ℚ) + 2)
      = PowerSeries.coeff (n + 1) ((PowerSeries.exp ℚ).subst g)
        + (c : ℚ) * PowerSeries.coeff n ((PowerSeries.exp ℚ).subst g) := by
    intro n
    have h := congrArg (PowerSeries.coeff (n + 1)) hd
    rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X] at h
    push_cast at h
    linear_combination h
  have hall : ∀ n : ℕ, PowerSeries.coeff n ((PowerSeries.exp ℚ).subst g)
        = (p509_w c n : ℚ) / (n.factorial : ℚ) ∧
      PowerSeries.coeff (n + 1) ((PowerSeries.exp ℚ).subst g)
        = (p509_w c (n + 1) : ℚ) / ((n + 1).factorial : ℚ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]
        norm_num [p509_w]
      · rw [h1]
        norm_num [p509_w]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hs n
      rw [ih.1, ih.2] at h
      have hf : ((n.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hw : (p509_w c (n + 2) : ℚ) = p509_w c (n + 1) + c * (n + 1) * p509_w c n := by
        rw [p509_w]
        push_cast
        ring
      have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [show n + 1 + 1 = n + 2 from rfl, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), hw]
      rw [Nat.factorial_succ, Nat.factorial_succ] at *
      push_cast at *
      field_simp at h ⊢
      linear_combination h
  ext n
  rw [PowerSeries.coeff_mk]
  exact (hall n).1

theorem p509_egfmain : PowerSeries.mk (fun n : ℕ => (a n : ℚ) / (n.factorial : ℚ)) =
        PowerSeries.C (1 / 3 : ℚ) * PowerSeries.exp ℚ
        - PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ).subst
            (PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * (PowerSeries.X + 2)) : PowerSeries ℚ)
        + PowerSeries.C (1 / 6 : ℚ) * (PowerSeries.exp ℚ).subst
            (PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * (3 * PowerSeries.X + 2)) : PowerSeries ℚ) := by
  have e2 : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := (map_ofNat _ 2).symm
  have e3 : (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ) := (map_ofNat _ 3).symm
  have d2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 := by
    rw [e2]
    exact PowerSeries.derivative_C
  have d3 : PowerSeries.derivative ℚ (3 : PowerSeries ℚ) = 0 := by
    rw [e3]
    exact PowerSeries.derivative_C
  have hc : PowerSeries.C (2⁻¹ : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [e2, ← map_mul]
    norm_num
  have g1 : (PowerSeries.exp ℚ).subst
      (PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * (PowerSeries.X + 2)) : PowerSeries ℚ)
      = PowerSeries.mk (fun n : ℕ => (p509_w 1 n : ℚ) / (n.factorial : ℚ)) := by
    apply p509_egf 1
    · simp only [one_div, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_add,
        zero_add, zero_mul, mul_zero]
    · simp only [one_div, Derivation.leibniz, map_add, PowerSeries.derivative_X, smul_eq_mul, mul_one,
        PowerSeries.derivative_C, mul_zero, add_zero, Nat.cast_one, map_one, one_mul, d2]
      linear_combination (PowerSeries.X + 1) * hc
  have g3 : (PowerSeries.exp ℚ).subst
      (PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * (3 * PowerSeries.X + 2)) : PowerSeries ℚ)
      = PowerSeries.mk (fun n : ℕ => (p509_w 3 n : ℚ) / (n.factorial : ℚ)) := by
    apply p509_egf 3
    · simp only [one_div, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_add,
        mul_zero, zero_add, zero_mul]
    · simp only [one_div, Derivation.leibniz, map_add, PowerSeries.derivative_X, smul_eq_mul, mul_one,
        PowerSeries.derivative_C, mul_zero, add_zero, Nat.cast_ofNat, d2, d3, ← e3]
      linear_combination (3 * PowerSeries.X + 1) * hc
  rw [g1, g3]
  ext n
  have h6 := p509_six n
  have h6' : 6 * (a n : ℚ) = (p509_w 3 n : ℚ) - 3 * (p509_w 1 n : ℚ) + 2 := by exact_mod_cast h6
  have hf : ((n.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h6a : (a n : ℚ) = ((p509_w 3 n : ℚ) - 3 * (p509_w 1 n : ℚ) + 2) / 6 := by linarith
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_exp]
  simp only [one_div, Algebra.algebraMap_self, map_inv₀, map_natCast]
  rw [h6a]
  ring

theorem p509_w1mono (n : ℕ) : p509_w 1 n ≤ p509_w 1 (n + 1) := by
  rcases n with _ | n
  · exact le_refl _
  · show p509_w 1 (n + 1) ≤ p509_w 1 (n + 1) + 1 * (n + 1) * p509_w 1 n
    exact Nat.le_add_right _ _

theorem p509_w1le (n : ℕ) : p509_w 1 (n + 1) ≤ (n + 1) * p509_w 1 n := by
  rcases n with _ | n
  · exact le_refl _
  · have h := Nat.mul_le_mul_left (n + 1) (p509_w1mono n)
    show p509_w 1 (n + 1) + 1 * (n + 1) * p509_w 1 n ≤ (n + 1 + 1) * p509_w 1 (n + 1)
    linarith

theorem p509_w13 (n : ℕ) : 2 * 3 ^ n * p509_w 1 n ≤ 3 * 2 ^ n * p509_w 3 n ∧
    2 * 3 ^ (n + 1) * p509_w 1 (n + 1) ≤ 3 * 2 ^ (n + 1) * p509_w 3 (n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨h1, h2⟩ := ih
    have e1 : p509_w 1 (n + 1 + 1) = p509_w 1 (n + 1) + 1 * (n + 1) * p509_w 1 n := rfl
    have e3 : p509_w 3 (n + 1 + 1) = p509_w 3 (n + 1) + 3 * (n + 1) * p509_w 3 n := rfl
    rw [e1, e3]
    have h3 := Nat.mul_le_mul_left (3 ^ n) (p509_w1le n)
    have h4 := Nat.mul_le_mul_left (n + 1) h1
    simp only [pow_succ] at h2 ⊢
    linarith

noncomputable def p509_G (n k : ℕ) : ℝ :=
  if 2 * k ≤ n then (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) * (3 / 2) ^ k else 0

theorem p509_Gstep (n k : ℕ) :
    p509_G (n + 2) (k + 1) = p509_G (n + 1) (k + 1) + 3 * ((n : ℝ) + 1) * p509_G n k := by
  unfold p509_G
  have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  by_cases h1 : 2 * k ≤ n
  · by_cases h2 : 2 * k + 1 ≤ n
    · rw [if_pos (by omega), if_pos (by omega), if_pos h1]
      obtain ⟨i, rfl⟩ : ∃ i, n = 2 * k + 1 + i := ⟨n - (2 * k + 1), by omega⟩
      have e1 : 2 * k + 1 + i + 2 - 2 * (k + 1) = i + 1 := by omega
      have e2 : 2 * k + 1 + i + 1 - 2 * (k + 1) = i := by omega
      have e3 : 2 * k + 1 + i - 2 * k = i + 1 := by omega
      rw [e1, e2, e3]
      have hi : ((i.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi1 : ((i + 1).factorial : ℝ) = ((i : ℝ) + 1) * (i.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have f2 : ((2 * k + 1 + i + 2).factorial : ℝ)
          = (2 * (k : ℝ) + 1 + i + 2) * ((2 * (k : ℝ) + 1 + i + 1) * ((2 * k + 1 + i).factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have f1 : ((2 * k + 1 + i + 1).factorial : ℝ)
          = (2 * (k : ℝ) + 1 + i + 1) * ((2 * k + 1 + i).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [f2, f1, hk1, hi1, pow_succ]
      push_cast
      field_simp
      ring
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1]
      have hn : n = 2 * k := by omega
      subst hn
      have e1 : 2 * k + 2 - 2 * (k + 1) = 0 := by omega
      have e3 : 2 * k - 2 * k = 0 := by omega
      rw [e1, e3]
      have f2 : ((2 * k + 2).factorial : ℝ)
          = (2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [f2, hk1, pow_succ, Nat.factorial_zero]
      push_cast
      field_simp
      ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg h1]
    ring

theorem p509_G0 (n : ℕ) : p509_G n 0 = 1 := by
  unfold p509_G
  rw [if_pos (by omega), show n - 2 * 0 = n from rfl, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero,
    mul_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem p509_Gtop (n : ℕ) : p509_G n (n + 1) = 0 := by
  unfold p509_G
  rw [if_neg (by omega)]

theorem p509_wF (n : ℕ) : (p509_w 3 n : ℝ) = ∑ k ∈ Finset.range (n + 1), p509_G n k ∧
    (p509_w 3 (n + 1) : ℝ) = ∑ k ∈ Finset.range (n + 2), p509_G (n + 1) k := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_one, p509_G0]
      exact Nat.cast_one
    · have h11 : p509_G (0 + 1) 1 = 0 := by
        unfold p509_G
        rw [if_neg (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_one, p509_G0, h11, add_zero]
      exact Nat.cast_one
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e3 : p509_w 3 (n + 1 + 1) = p509_w 3 (n + 1) + 3 * (n + 1) * p509_w 3 n := rfl
    rw [e3]
    push_cast
    rw [ih.1, ih.2]
    have s1 : ∑ k ∈ Finset.range (n + 1 + 2), p509_G (n + 1 + 1) k
        = ∑ k ∈ Finset.range (n + 2), p509_G (n + 2) (k + 1) + p509_G (n + 2) 0 :=
      Finset.sum_range_succ' _ _
    have s2 : ∑ k ∈ Finset.range (n + 2), p509_G (n + 2) (k + 1)
        = ∑ k ∈ Finset.range (n + 2), p509_G (n + 1) (k + 1)
          + 3 * ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 2), p509_G n k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => p509_Gstep n k)
    have s3 : ∑ k ∈ Finset.range (n + 2), p509_G (n + 1) (k + 1)
        = ∑ k ∈ Finset.range (n + 1), p509_G (n + 1) (k + 1) + p509_G (n + 1) (n + 1 + 1) :=
      Finset.sum_range_succ _ _
    have s4 : ∑ k ∈ Finset.range (n + 2), p509_G (n + 1) k
        = ∑ k ∈ Finset.range (n + 1), p509_G (n + 1) (k + 1) + p509_G (n + 1) 0 :=
      Finset.sum_range_succ' _ _
    have s5 : ∑ k ∈ Finset.range (n + 2), p509_G n k
        = ∑ k ∈ Finset.range (n + 1), p509_G n k + p509_G n (n + 1) :=
      Finset.sum_range_succ _ _
    rw [s1, s2, s3, s4, s5, p509_G0, p509_G0, p509_Gtop, p509_Gtop]
    ring

noncomputable def p509_q (N m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - (i : ℝ) / N)

theorem p509_sumid (m : ℕ) : ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * (m - 1) / 2 := by
  induction m with
  | zero => rw [Finset.sum_range_zero, Nat.cast_zero, zero_mul, zero_div]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem p509_q_le (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    p509_q N m ≤ Real.exp (-((m : ℝ) * (m - 1) / (2 * N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : p509_q N m ≤ ∏ i ∈ Finset.range m, Real.exp (-((i : ℝ) / N)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hm))
      rw [sub_nonneg, div_le_one hN']
      exact hi'
    · intro i hi
      have h1 := Real.add_one_le_exp (-((i : ℝ) / N))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, p509_sumid] at h
  have e : -((m : ℝ) * (m - 1) / (2 * N)) = -((m : ℝ) * (m - 1) / 2 / N) := by ring
  rw [e]
  exact h

theorem p509_exp_lb (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have hx : 0 < 1 - x := by linarith
  have ht : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hx]
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  have h2 : Real.exp (-(x + 2 * x ^ 2)) ≤ Real.exp (-(x / (1 - x))) := Real.exp_le_exp.mpr (by linarith)
  have h3 := Real.add_one_le_exp (x / (1 - x))
  have h4 : (x / (1 - x) + 1) * (1 - x) = 1 := by
    rw [add_mul, div_mul_cancel₀ _ hx.ne']
    ring
  have h5 : 1 ≤ (1 - x) * Real.exp (x / (1 - x)) := by
    have := mul_le_mul_of_nonneg_right h3 hx.le
    linarith
  have h6 : (Real.exp (x / (1 - x)))⁻¹ ≤ 1 - x := by
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    exact h5
  rw [Real.exp_neg (x / (1 - x))] at h2
  linarith

theorem p509_q_ge (N m : ℕ) (hN : 1 ≤ N) (hm : 2 * m ≤ N + 2) :
    Real.exp (-((m : ℝ) * (m - 1) / (2 * N)) - 2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤ p509_q N m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ∏ i ∈ Finset.range m, Real.exp (-((i : ℝ) / N + 2 * ((i : ℝ) / N) ^ 2)) ≤ p509_q N m := by
    apply Finset.prod_le_prod
    · intro i hi
      exact (Real.exp_pos _).le
    · intro i hi
      have hi' : 2 * i ≤ N := by
        have := Finset.mem_range.mp hi
        omega
      have hi2 : (2 * (i : ℝ)) ≤ N := by exact_mod_cast hi'
      apply p509_exp_lb
      · positivity
      · rw [div_le_iff₀ hN']
        linarith
  rw [← Real.exp_sum] at h
  refine le_trans (Real.exp_le_exp.mpr ?_) h
  have hs : ∑ i ∈ Finset.range m, (-((i : ℝ) / N + 2 * ((i : ℝ) / N) ^ 2))
      = -((m : ℝ) * (m - 1) / 2 / N) - 2 * (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_div, p509_sumid, ← Finset.mul_sum]
    simp only [div_pow]
    rw [← Finset.sum_div]
    ring
  have hq : ∑ i ∈ Finset.range m, (i : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have hle : ∑ i ∈ Finset.range m, (i : ℝ) ^ 2 ≤ ∑ i ∈ Finset.range m, (m : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
      exact pow_le_pow_left₀ (Nat.cast_nonneg i) hi' 2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    linarith [hle, (by ring : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3)]
  rw [hs]
  have hd : 2 * (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have e : (m : ℝ) * (m - 1) / (2 * N) = (m : ℝ) * (m - 1) / 2 / N := by ring
  linarith

noncomputable def p509_t (μ : ℝ) (p m : ℕ) : ℝ := μ ^ m / ((2 * m + p).factorial : ℝ)

theorem p509_desc (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    (N.descFactorial m : ℝ) = (N : ℝ) ^ m * p509_q N m := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction m with
  | zero =>
    rw [Nat.descFactorial_zero, Nat.cast_one, pow_zero, one_mul]
    unfold p509_q
    rw [Finset.prod_range_zero]
  | succ k ih =>
    have ih' := ih (by omega)
    have e : p509_q N (k + 1) = p509_q N k * (1 - (k : ℝ) / N) := by
      unfold p509_q
      exact Finset.prod_range_succ _ _
    have h : (N : ℝ) * (1 - (k : ℝ) / N) = N - k := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hN']
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih', e, Nat.cast_sub (by omega), pow_succ, ← h]
    ring

theorem p509_exact (N p : ℕ) (hN : 1 ≤ N) (hp : p ≤ 1) :
    (p509_w 3 (2 * N + p) : ℝ) = ((2 * N + p).factorial : ℝ) * (3 / 2) ^ N / (N.factorial : ℝ)
      * ∑ m ∈ Finset.range (N + 1), p509_t (2 * N / 3) p m * p509_q N m := by
  rw [(p509_wF (2 * N + p)).1]
  have hsub : ∑ k ∈ Finset.range (2 * N + p + 1), p509_G (2 * N + p) k
      = ∑ k ∈ Finset.range (N + 1), p509_G (2 * N + p) k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_range] at hk
      unfold p509_G
      rw [if_neg (by omega)]
  rw [hsub.trans (Finset.sum_range_reflect (fun k => p509_G (2 * N + p) k) (N + 1)).symm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ N := by
    have := Finset.mem_range.mp hm
    omega
  have e0 : N + 1 - 1 - m = N - m := by omega
  show p509_G (2 * N + p) (N + 1 - 1 - m) = _
  rw [e0]
  unfold p509_G p509_t
  rw [if_pos (by omega)]
  have e1 : 2 * N + p - 2 * (N - m) = 2 * m + p := by omega
  rw [e1]
  have hD := Nat.factorial_mul_descFactorial hm'
  have hD' : (N.factorial : ℝ) = ((N - m).factorial : ℝ) * ((N : ℝ) ^ m * p509_q N m) := by
    rw [← p509_desc N m hN hm', ← Nat.cast_mul, hD]
  have hP : (3 / 2 : ℝ) ^ N = (3 / 2) ^ (N - m) * (3 / 2) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  have hXY : (N : ℝ) ^ m = (3 / 2 : ℝ) ^ m * (2 * N / 3) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  have hd0 : (N.descFactorial m : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro h0
    have := Nat.descFactorial_eq_zero_iff_lt.mp h0
    omega
  rw [p509_desc N m hN hm'] at hd0
  have hq : p509_q N m ≠ 0 := right_ne_zero_of_mul hd0
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY : (2 * (N : ℝ) / 3) ^ m ≠ 0 := pow_ne_zero _ (by positivity)
  have hX : (3 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hF : (((2 * m + p).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hDD : (((N - m).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hD', hP, hXY]
  field_simp

theorem p509_tshift2 (μ : ℝ) (p m : ℕ) :
    p509_t μ p (m + 1) * ((2 * ((m + 1 : ℕ) : ℝ) + p) * (2 * ((m + 1 : ℕ) : ℝ) + p - 1)) = μ * p509_t μ p m := by
  unfold p509_t
  have hf : ((2 * (m + 1) + p).factorial : ℝ)
      = (2 * ((m : ℝ) + 1) + p) * (2 * ((m : ℝ) + 1) + p - 1) * ((2 * m + p).factorial : ℝ) := by
    rw [show 2 * (m + 1) + p = (2 * m + p) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h1 : (((2 * m + p).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 * ((m : ℝ) + 1) + p) ≠ 0 := by positivity
  have h3 : (2 * ((m : ℝ) + 1) + p - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  rw [hf, pow_succ]
  push_cast
  field_simp

theorem p509_shift1 (F : ℕ → ℝ) (s : ℝ) (h0 : F 0 = 0) (hs : HasSum (fun m => F (m + 1)) s) : HasSum F s := by
  have h2 := (hasSum_nat_add_iff 1).mp hs
  rw [Finset.sum_range_one, h0, add_zero] at h2
  exact h2

theorem p509_shift2 (F : ℕ → ℝ) (s : ℝ) (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hs : HasSum (fun m => F (m + 2)) s) : HasSum F s := by
  have h2 := (hasSum_nat_add_iff 2).mp hs
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, add_zero, add_zero] at h2
  exact h2

theorem p509_mom2 (μ A : ℝ) (p : ℕ) (hp : p ≤ 1) (h : HasSum (p509_t μ p) A) :
    HasSum (fun m : ℕ => p509_t μ p m * ((2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1))) (μ * A) := by
  apply p509_shift1
  · show p509_t μ p 0 * ((2 * ((0 : ℕ) : ℝ) + p) * (2 * ((0 : ℕ) : ℝ) + p - 1)) = 0
    interval_cases p <;> norm_num
  · have e : (fun m : ℕ => p509_t μ p (m + 1)
        * ((2 * ((m + 1 : ℕ) : ℝ) + p) * (2 * ((m + 1 : ℕ) : ℝ) + p - 1))) = fun m => μ * p509_t μ p m :=
      funext (p509_tshift2 μ p)
    show HasSum (fun m : ℕ => p509_t μ p (m + 1)
        * ((2 * ((m + 1 : ℕ) : ℝ) + p) * (2 * ((m + 1 : ℕ) : ℝ) + p - 1))) (μ * A)
    rw [e]
    exact h.mul_left μ

theorem p509_tshift4 (μ : ℝ) (p m : ℕ) :
    p509_t μ p (m + 2) * ((2 * ((m + 2 : ℕ) : ℝ) + p) * (2 * ((m + 2 : ℕ) : ℝ) + p - 1)
      * (2 * ((m + 2 : ℕ) : ℝ) + p - 2) * (2 * ((m + 2 : ℕ) : ℝ) + p - 3)) = μ ^ 2 * p509_t μ p m := by
  have s1 := p509_tshift2 μ p (m + 1)
  have s2 := p509_tshift2 μ p m
  rw [show m + 1 + 1 = m + 2 from rfl] at s1
  push_cast at s1 s2 ⊢
  have e1 : p509_t μ p (m + 2) * ((2 * ((m : ℝ) + 2) + p) * (2 * ((m : ℝ) + 2) + p - 1)
      * (2 * ((m : ℝ) + 2) + p - 2) * (2 * ((m : ℝ) + 2) + p - 3))
      = (p509_t μ p (m + 2) * ((2 * ((m : ℝ) + 2) + p) * (2 * ((m : ℝ) + 2) + p - 1)))
        * ((2 * ((m : ℝ) + 1) + p) * (2 * ((m : ℝ) + 1) + p - 1)) := by
    ring
  rw [e1, s1]
  linear_combination μ * s2

theorem p509_mom4 (μ A : ℝ) (p : ℕ) (hp : p ≤ 1) (h : HasSum (p509_t μ p) A) :
    HasSum (fun m : ℕ => p509_t μ p m * ((2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1)
      * (2 * (m : ℝ) + p - 2) * (2 * (m : ℝ) + p - 3))) (μ ^ 2 * A) := by
  apply p509_shift2
  · show p509_t μ p 0 * ((2 * ((0 : ℕ) : ℝ) + p) * (2 * ((0 : ℕ) : ℝ) + p - 1)
      * (2 * ((0 : ℕ) : ℝ) + p - 2) * (2 * ((0 : ℕ) : ℝ) + p - 3)) = 0
    interval_cases p <;> norm_num
  · show p509_t μ p 1 * ((2 * ((1 : ℕ) : ℝ) + p) * (2 * ((1 : ℕ) : ℝ) + p - 1)
      * (2 * ((1 : ℕ) : ℝ) + p - 2) * (2 * ((1 : ℕ) : ℝ) + p - 3)) = 0
    interval_cases p <;> norm_num
  · have e : (fun m : ℕ => p509_t μ p (m + 2) * ((2 * ((m + 2 : ℕ) : ℝ) + p) * (2 * ((m + 2 : ℕ) : ℝ) + p - 1)
        * (2 * ((m + 2 : ℕ) : ℝ) + p - 2) * (2 * ((m + 2 : ℕ) : ℝ) + p - 3))) = fun m => μ ^ 2 * p509_t μ p m :=
      funext (p509_tshift4 μ p)
    show HasSum (fun m : ℕ => p509_t μ p (m + 2) * ((2 * ((m + 2 : ℕ) : ℝ) + p) * (2 * ((m + 2 : ℕ) : ℝ) + p - 1)
        * (2 * ((m + 2 : ℕ) : ℝ) + p - 2) * (2 * ((m + 2 : ℕ) : ℝ) + p - 3))) (μ ^ 2 * A)
    rw [e]
    exact h.mul_left (μ ^ 2)

theorem p509_sum0 (l : ℝ) : HasSum (p509_t (l ^ 2) 0) (Real.cosh l) := by
  have h := Real.hasSum_cosh l
  have e : p509_t (l ^ 2) 0 = fun n : ℕ => l ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    funext n
    unfold p509_t
    rw [← pow_mul, add_zero]
  rw [e]
  exact h

theorem p509_sum1 (l : ℝ) (hl : l ≠ 0) : HasSum (p509_t (l ^ 2) 1) (Real.sinh l / l) := by
  have h := (Real.hasSum_sinh l).mul_left (l⁻¹)
  have e : p509_t (l ^ 2) 1 = fun n : ℕ => l⁻¹ * (l ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
    funext n
    unfold p509_t
    rw [← pow_mul, pow_succ]
    field_simp
  rw [e, div_eq_inv_mul]
  exact h

theorem p509_ptU (x l r : ℝ) (hl : 0 < l) (hJ : 0 ≤ x * (x - 1)) (hr : r ^ 2 ≤ 18 * (x * (x - 1)) + 18) :
    (x * (x - 1) - l ^ 2 - r) ^ 2 ≤ (2 + 4 / l) * (x * (x - 1) * (x - 2) * (x - 3))
      + (40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) * (x * (x - 1)) + 2 * l ^ 4 + 36 := by
  have key : (2 + 4 / l) * (x * (x - 1) * (x - 2) * (x - 3))
      + (40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) * (x * (x - 1)) + 2 * l ^ 4 + 36
      - (x * (x - 1) - l ^ 2 - r) ^ 2
      = (x * (x - 1) - l ^ 2 + r) ^ 2 + 2 * (18 * (x * (x - 1)) + 18 - r ^ 2)
        + 4 / l * ((x * (x - 1)) * (x - 2 - l - 1 / 2) ^ 2) := by
    field_simp
    ring
  have h3 : 0 ≤ 4 / l * ((x * (x - 1)) * (x - 2 - l - 1 / 2) ^ 2) :=
    mul_nonneg (div_nonneg (by norm_num) hl.le) (mul_nonneg hJ (sq_nonneg _))
  linarith [sq_nonneg (x * (x - 1) - l ^ 2 + r)]

theorem p509_ptZ (x l : ℝ) (hl : 0 < l) (hJ : 0 ≤ x * (x - 1)) :
    x ^ 3 ≤ (x * (x - 1) * (x - 2) * (x - 3)) / (2 * l)
      + ((l + 1 / 2) ^ 2 / (2 * l) + 4) * (x * (x - 1)) + 1 := by
  have key : (x * (x - 1) * (x - 2) * (x - 3)) / (2 * l)
      + ((l + 1 / 2) ^ 2 / (2 * l) + 4) * (x * (x - 1)) + 1 - x ^ 3
      = 1 / (2 * l) * ((x * (x - 1)) * (x - 2 - l - 1 / 2) ^ 2) + (x - 1) ^ 2 := by
    field_simp
    ring
  have h3 : 0 ≤ 1 / (2 * l) * ((x * (x - 1)) * (x - 2 - l - 1 / 2) ^ 2) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (mul_nonneg hJ (sq_nonneg _))
  linarith [sq_nonneg (x - 1)]

theorem p509_expU (w : ℝ) (hw : w ≤ 1) : Real.exp w ≤ 1 + w + w ^ 2 := by
  by_cases h : -1 ≤ w
  · have h1 := Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨h, hw⟩)
    have h2 := (abs_le.mp h1).2
    linarith
  · have h1 : Real.exp w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith

theorem p509_nn (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · rw [Nat.cast_zero, zero_mul]
  · have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

theorem p509_q_zero (N m : ℕ) (hN : 1 ≤ N) (hm : N < m) : p509_q N m = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold p509_q
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hm)
  rw [div_self hN', sub_self]

theorem p509_q_nonneg (N m : ℕ) (hN : 1 ≤ N) : 0 ≤ p509_q N m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases h : m ≤ N
  · unfold p509_q
    apply Finset.prod_nonneg
    intro i hi
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) h))
    rw [sub_nonneg, div_le_one hN']
    exact hi'
  · rw [p509_q_zero N m hN (by omega)]

theorem p509_QU (N m : ℕ) (hN : 1 ≤ N) (u : ℝ) (hu : u = (m : ℝ) * (m - 1) / (2 * N) - 1 / 12) :
    p509_q N m ≤ Real.exp (-(1 / 12)) * (1 - u + u ^ 2) := by
  have hE := Real.exp_pos (-(1 / 12 : ℝ))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases h : m ≤ N
  · have h1 := p509_q_le N m hN h
    have hy : 0 ≤ (m : ℝ) * (m - 1) / (2 * N) := div_nonneg (p509_nn m) (by positivity)
    have e : -((m : ℝ) * (m - 1) / (2 * N)) = -(1 / 12) + (-u) := by
      rw [hu]
      ring
    rw [e, Real.exp_add] at h1
    have h2 := p509_expU (-u) (by rw [hu]; linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hE.le
    have e2 : (1 : ℝ) + -u + (-u) ^ 2 = 1 - u + u ^ 2 := by ring
    rw [e2] at h3
    linarith
  · rw [p509_q_zero N m hN (by omega)]
    have h1 : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    exact (mul_pos hE h1).le

theorem p509_QL (N m : ℕ) (hN : 4 ≤ N) (u z : ℝ) (hu : u = (m : ℝ) * (m - 1) / (2 * N) - 1 / 12)
    (hz : z = 2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2) :
    Real.exp (-(1 / 12)) * (1 - u - z) ≤ p509_q N m := by
  have hE := Real.exp_pos (-(1 / 12 : ℝ))
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  by_cases h : 2 * m ≤ N + 2
  · have h1 := p509_q_ge N m (by omega) h
    have e : -((m : ℝ) * (m - 1) / (2 * N)) - 2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2 = -(1 / 12) + (-u - z) := by
      rw [hu, hz]
      ring
    rw [e, Real.exp_add] at h1
    have h2 := Real.add_one_le_exp (-u - z)
    have h3 := mul_le_mul_of_nonneg_left h2 hE.le
    linarith
  · have hq := p509_q_nonneg N m (by omega)
    have hz0 : 0 ≤ z := by
      rw [hz]
      positivity
    have hm : ((N : ℝ) + 3) ≤ 2 * m := by exact_mod_cast (by omega : N + 3 ≤ 2 * m)
    have hu1 : 1 ≤ u := by
      rw [hu, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have h5 : ((N : ℝ) + 3) * ((N : ℝ) + 1) ≤ (2 * (m : ℝ)) * (2 * (m : ℝ) - 2) :=
        mul_le_mul hm (by linarith) (by linarith) (by linarith)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - 4) (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2 / 3)]
    have h6 : 0 ≤ Real.exp (-(1 / 12)) * (u + z - 1) := mul_nonneg hE.le (by linarith)
    linarith

noncomputable def p509_J2 (p m : ℕ) : ℝ := (2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1)

noncomputable def p509_J4 (p m : ℕ) : ℝ :=
  (2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1) * (2 * (m : ℝ) + p - 2) * (2 * (m : ℝ) + p - 3)

theorem p509_hs (μ A : ℝ) (p : ℕ) (hp : p ≤ 1) (h : HasSum (p509_t μ p) A) (c0 c2 c4 : ℝ) :
    HasSum (fun m : ℕ => p509_t μ p m * (c0 + c2 * p509_J2 p m + c4 * p509_J4 p m))
      ((c0 + c2 * μ + c4 * μ ^ 2) * A) := by
  have h2 : HasSum (fun m : ℕ => p509_t μ p m * p509_J2 p m) (μ * A) := p509_mom2 μ A p hp h
  have h4 : HasSum (fun m : ℕ => p509_t μ p m * p509_J4 p m) (μ ^ 2 * A) := p509_mom4 μ A p hp h
  have h3 := ((h.mul_left c0).add (h2.mul_left c2)).add (h4.mul_left c4)
  have e : (fun m : ℕ => p509_t μ p m * (c0 + c2 * p509_J2 p m + c4 * p509_J4 p m))
      = fun m => c0 * p509_t μ p m + c2 * (p509_t μ p m * p509_J2 p m)
        + c4 * (p509_t μ p m * p509_J4 p m) := by
    funext m
    ring
  have e2 : (c0 + c2 * μ + c4 * μ ^ 2) * A = c0 * A + c2 * (μ * A) + c4 * (μ ^ 2 * A) := by ring
  rw [e, e2]
  exact h3

theorem p509_pt (N p m : ℕ) (hp : p ≤ 1) (l : ℝ) (hl : 0 < l) (hNl : (N : ℝ) = 3 * l ^ 2 / 2) :
    ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) ^ 2 ≤ ((2 + 4 / l) * p509_J4 p m
      + (40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) * p509_J2 p m + 2 * l ^ 4 + 36) / (144 * l ^ 4) ∧
    2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ (p509_J4 p m / (2 * l)
      + ((l + 1 / 2) ^ 2 / (2 * l) + 4) * p509_J2 p m + 1) / (9 * l ^ 4) := by
  have hJ : 0 ≤ (2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1) := by
    have h := p509_nn (2 * m + p)
    push_cast at h
    exact h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr : ((2 * (p : ℝ) + 1) * (2 * (m : ℝ) + p) - p * (p + 2)) ^ 2
      ≤ 18 * ((2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1)) + 18 := by
    interval_cases p
    · norm_num
      nlinarith [sq_nonneg (2 * (m : ℝ) - 1)]
    · norm_num
      nlinarith [sq_nonneg (2 * (m : ℝ) + 1)]
  have h1 := p509_ptU (2 * (m : ℝ) + p) l ((2 * (p : ℝ) + 1) * (2 * (m : ℝ) + p) - p * (p + 2)) hl hJ hr
  have h2 := p509_ptZ (2 * (m : ℝ) + p) l hl hJ
  have hl2 : (0 : ℝ) < l ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have e : (m : ℝ) * (m - 1) / (2 * N) - 1 / 12
        = ((2 * (m : ℝ) + p) * (2 * (m : ℝ) + p - 1) - l ^ 2
          - ((2 * (p : ℝ) + 1) * (2 * (m : ℝ) + p) - p * (p + 2))) / (12 * l ^ 2) := by
      rw [hNl]
      field_simp
      ring
    have e2 : (12 * l ^ 2) ^ 2 = 144 * l ^ 4 := by ring
    rw [e, div_pow, e2]
    unfold p509_J2 p509_J4
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · have e : 2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2 = (2 * (m : ℝ)) ^ 3 / (9 * l ^ 4) := by
      rw [hNl]
      field_simp
      ring
    rw [e]
    unfold p509_J2 p509_J4
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h3 : (2 * (m : ℝ)) ^ 3 ≤ (2 * (m : ℝ) + p) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith

theorem p509_SU (N p : ℕ) (hN : 1 ≤ N) (hp : p ≤ 1) (l t A : ℝ) (hl : 0 < l) (ht : 0 < t)
    (hNl : (N : ℝ) = 3 * l ^ 2 / 2) (hA : HasSum (p509_t (l ^ 2) p) A) :
    ∑ m ∈ Finset.range (N + 1), p509_t (l ^ 2) p m * p509_q N m
      ≤ Real.exp (-(1 / 12)) * (1 + t / 2 + (1 + 1 / (2 * t))
        * ((8 * l ^ 3 + 44 * l ^ 2 + l + 36) / (144 * l ^ 4))) * A := by
  have hE := Real.exp_pos (-(1 / 12 : ℝ))
  have hS : HasSum (fun m : ℕ => p509_t (l ^ 2) p m * p509_q N m)
      (∑ m ∈ Finset.range (N + 1), p509_t (l ^ 2) p m * p509_q N m) := by
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [p509_q_zero N m hN (by omega), mul_zero]
  have htn : ∀ m, 0 ≤ p509_t (l ^ 2) p m :=
    fun m => div_nonneg (pow_nonneg (by positivity) m) (Nat.cast_nonneg _)
  have hG := p509_hs (l ^ 2) A p hp hA
    (Real.exp (-(1 / 12)) * (1 + t / 2 + (1 + 1 / (2 * t)) * ((2 * l ^ 4 + 36) / (144 * l ^ 4))))
    (Real.exp (-(1 / 12)) * (1 + 1 / (2 * t)) * ((40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) / (144 * l ^ 4)))
    (Real.exp (-(1 / 12)) * (1 + 1 / (2 * t)) * ((2 + 4 / l) / (144 * l ^ 4)))
  have hle := hasSum_le (fun m => mul_le_mul_of_nonneg_left (?_ : p509_q N m ≤ _) (htn m)) hS hG
  · refine le_trans hle (le_of_eq ?_)
    congr 1
    field_simp
    ring
  · obtain ⟨hu2, -⟩ := p509_pt N p m hp l hl hNl
    have h1 := p509_QU N m hN _ rfl
    have h4 : -((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)
        ≤ t / 2 + 1 / (2 * t) * ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) ^ 2 := by
      have e : t / 2 + 1 / (2 * t) * ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) ^ 2
          + ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)
          = 1 / (2 * t) * (t + ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)) ^ 2 := by
        field_simp
        ring
      have h5 : 0 ≤ 1 / (2 * t) * (t + ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)) ^ 2 := by positivity
      linarith
    have hpos : (0 : ℝ) ≤ 1 + 1 / (2 * t) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hu2 hpos
    have h7 : 1 - ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) + ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) ^ 2
        ≤ 1 + t / 2 + (1 + 1 / (2 * t)) * (((2 + 4 / l) * p509_J4 p m
          + (40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) * p509_J2 p m + 2 * l ^ 4 + 36) / (144 * l ^ 4)) := by
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hE.le
    refine le_trans h1 (le_trans h8 (le_of_eq ?_))
    ring

theorem p509_SL (N p : ℕ) (hN : 4 ≤ N) (hp : p ≤ 1) (l t A : ℝ) (hl : 0 < l) (ht : 0 < t)
    (hNl : (N : ℝ) = 3 * l ^ 2 / 2) (hA : HasSum (p509_t (l ^ 2) p) A) :
    Real.exp (-(1 / 12)) * (1 - t / 2 - 1 / (2 * t) * ((8 * l ^ 3 + 44 * l ^ 2 + l + 36) / (144 * l ^ 4))
        - (l ^ 3 + 9 / 2 * l ^ 2 + l / 8 + 1) / (9 * l ^ 4)) * A
      ≤ ∑ m ∈ Finset.range (N + 1), p509_t (l ^ 2) p m * p509_q N m := by
  have hE := Real.exp_pos (-(1 / 12 : ℝ))
  have hS : HasSum (fun m : ℕ => p509_t (l ^ 2) p m * p509_q N m)
      (∑ m ∈ Finset.range (N + 1), p509_t (l ^ 2) p m * p509_q N m) := by
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [p509_q_zero N m (by omega) (by omega), mul_zero]
  have htn : ∀ m, 0 ≤ p509_t (l ^ 2) p m :=
    fun m => div_nonneg (pow_nonneg (by positivity) m) (Nat.cast_nonneg _)
  have hG := p509_hs (l ^ 2) A p hp hA
    (Real.exp (-(1 / 12)) * (1 - t / 2 - 1 / (2 * t) * ((2 * l ^ 4 + 36) / (144 * l ^ 4)) - 1 / (9 * l ^ 4)))
    (Real.exp (-(1 / 12)) * (-(1 / (2 * t)) * ((40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) / (144 * l ^ 4))
      - ((l + 1 / 2) ^ 2 / (2 * l) + 4) / (9 * l ^ 4)))
    (Real.exp (-(1 / 12)) * (-(1 / (2 * t)) * ((2 + 4 / l) / (144 * l ^ 4)) - 1 / (2 * l) / (9 * l ^ 4)))
  have hle := hasSum_le (fun m => mul_le_mul_of_nonneg_left (?_ : _ ≤ p509_q N m) (htn m)) hG hS
  · refine le_trans (le_of_eq ?_) hle
    congr 1
    field_simp
    ring
  · obtain ⟨hu2, hz2⟩ := p509_pt N p m hp l hl hNl
    have h1 := p509_QL N m hN _ _ rfl rfl
    have h4 : ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)
        ≤ t / 2 + 1 / (2 * t) * ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) ^ 2 := by
      have e : t / 2 + 1 / (2 * t) * ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) ^ 2
          - ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)
          = 1 / (2 * t) * (t - ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)) ^ 2 := by
        field_simp
        ring
      have h5 : 0 ≤ 1 / (2 * t) * (t - ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12)) ^ 2 := by positivity
      linarith
    have hpos : (0 : ℝ) ≤ 1 / (2 * t) := by positivity
    have h6 := mul_le_mul_of_nonneg_left hu2 hpos
    have h7 : 1 - t / 2 - 1 / (2 * t) * (((2 + 4 / l) * p509_J4 p m
          + (40 + 4 * (l + 1 / 2) ^ 2 / l - 4 * l ^ 2) * p509_J2 p m + 2 * l ^ 4 + 36) / (144 * l ^ 4))
        - (p509_J4 p m / (2 * l) + ((l + 1 / 2) ^ 2 / (2 * l) + 4) * p509_J2 p m + 1) / (9 * l ^ 4)
        ≤ 1 - ((m : ℝ) * (m - 1) / (2 * N) - 1 / 12) - 2 * (m : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hE.le
    refine le_trans (le_trans (le_of_eq ?_) h8) h1
    ring

noncomputable def p509_l (N : ℕ) : ℝ := Real.sqrt (2 * (N : ℝ) / 3)

noncomputable def p509_A (p N : ℕ) : ℝ :=
  if p = 0 then Real.cosh (p509_l N) else Real.sinh (p509_l N) / p509_l N

noncomputable def p509_S (p N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), p509_t (2 * (N : ℝ) / 3) p m * p509_q N m

noncomputable def p509_PU (t : ℝ) : ℝ :=
  t / 2 + (8 * t ^ 2 + 44 * t ^ 4 + t ^ 6 + 36 * t ^ 8) / 144 + (8 * t + 44 * t ^ 3 + t ^ 5 + 36 * t ^ 7) / 288

noncomputable def p509_PL (t : ℝ) : ℝ :=
  t / 2 + (8 * t + 44 * t ^ 3 + t ^ 5 + 36 * t ^ 7) / 288 + (t ^ 2 + 9 / 2 * t ^ 4 + t ^ 6 / 8 + t ^ 8) / 9

theorem p509_l_pos (N : ℕ) (hN : 1 ≤ N) : 0 < p509_l N := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  exact Real.sqrt_pos.mpr (by positivity)

theorem p509_l_sq (N : ℕ) : p509_l N ^ 2 = 2 * (N : ℝ) / 3 := Real.sq_sqrt (by positivity)

theorem p509_A_pos (p N : ℕ) (hN : 1 ≤ N) : 0 < p509_A p N := by
  unfold p509_A
  split_ifs
  · exact Real.cosh_pos _
  · have hl := p509_l_pos N hN
    have h1 : 0 < Real.sinh (p509_l N) := by
      rw [Real.sinh_eq]
      have h2 := Real.exp_lt_exp.mpr (by linarith : -(p509_l N) < p509_l N)
      linarith
    exact div_pos h1 hl

theorem p509_A_sum (p N : ℕ) (hp : p ≤ 1) (hN : 1 ≤ N) : HasSum (p509_t (p509_l N ^ 2) p) (p509_A p N) := by
  unfold p509_A
  interval_cases p
  · rw [if_pos rfl]
    exact p509_sum0 _
  · rw [if_neg (by norm_num)]
    exact p509_sum1 _ (p509_l_pos N hN).ne'

theorem p509_l_tendsto : Filter.Tendsto p509_l Filter.atTop Filter.atTop := by
  show Filter.Tendsto (fun N : ℕ => Real.sqrt (2 * (N : ℝ) / 3)) Filter.atTop Filter.atTop
  apply Real.tendsto_sqrt_atTop.comp
  apply Filter.Tendsto.atTop_div_const (by norm_num)
  exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop

theorem p509_SA (p N : ℕ) (hp : p ≤ 1) (hN : 4 ≤ N) :
    Real.exp (-(1 / 12)) * (1 - p509_PL ((Real.sqrt (p509_l N))⁻¹)) ≤ p509_S p N / p509_A p N ∧
    p509_S p N / p509_A p N ≤ Real.exp (-(1 / 12)) * (1 + p509_PU ((Real.sqrt (p509_l N))⁻¹)) := by
  have hl := p509_l_pos N (by omega)
  have hsq := p509_l_sq N
  have hNl : (N : ℝ) = 3 * p509_l N ^ 2 / 2 := by linarith
  have hs : 0 < Real.sqrt (p509_l N) := Real.sqrt_pos.mpr hl
  have ht : 0 < (Real.sqrt (p509_l N))⁻¹ := inv_pos.mpr hs
  have hA := p509_A_sum p N hp (by omega)
  have hAp := p509_A_pos p N (by omega)
  have hU := p509_SU N p (by omega) hp (p509_l N) ((Real.sqrt (p509_l N))⁻¹) (p509_A p N) hl ht hNl hA
  have hL := p509_SL N p hN hp (p509_l N) ((Real.sqrt (p509_l N))⁻¹) (p509_A p N) hl ht hNl hA
  have hS : p509_S p N = ∑ m ∈ Finset.range (N + 1), p509_t (p509_l N ^ 2) p m * p509_q N m := by
    unfold p509_S
    rw [hsq]
  have hls : p509_l N = Real.sqrt (p509_l N) ^ 2 := (Real.sq_sqrt hl.le).symm
  rw [← hS] at hU hL
  generalize Real.sqrt (p509_l N) = s at hs ht hU hL hls ⊢
  rw [hls] at hU hL
  constructor
  · rw [le_div_iff₀ hAp]
    refine le_trans (le_of_eq ?_) hL
    congr 1
    unfold p509_PL
    field_simp
    ring
  · rw [div_le_iff₀ hAp]
    refine le_trans hU (le_of_eq ?_)
    congr 1
    unfold p509_PU
    field_simp
    ring

theorem p509_Slim (p : ℕ) (hp : p ≤ 1) :
    Filter.Tendsto (fun N : ℕ => p509_S p N / p509_A p N) Filter.atTop (nhds (Real.exp (-(1 / 12)))) := by
  have ht : Filter.Tendsto (fun N : ℕ => (Real.sqrt (p509_l N))⁻¹) Filter.atTop (nhds 0) :=
    (Real.tendsto_sqrt_atTop.comp p509_l_tendsto).inv_tendsto_atTop
  have cU : Continuous (fun t : ℝ => Real.exp (-(1 / 12)) * (1 + p509_PU t)) := by
    unfold p509_PU
    fun_prop
  have cL : Continuous (fun t : ℝ => Real.exp (-(1 / 12)) * (1 - p509_PL t)) := by
    unfold p509_PL
    fun_prop
  have hU : Filter.Tendsto (fun N : ℕ => Real.exp (-(1 / 12)) * (1 + p509_PU ((Real.sqrt (p509_l N))⁻¹)))
      Filter.atTop (nhds (Real.exp (-(1 / 12)))) := by
    have h := (cU.tendsto 0).comp ht
    have e : Real.exp (-(1 / 12)) * (1 + p509_PU 0) = Real.exp (-(1 / 12)) := by
      unfold p509_PU
      norm_num
    rw [e] at h
    exact h
  have hL : Filter.Tendsto (fun N : ℕ => Real.exp (-(1 / 12)) * (1 - p509_PL ((Real.sqrt (p509_l N))⁻¹)))
      Filter.atTop (nhds (Real.exp (-(1 / 12)))) := by
    have h := (cL.tendsto 0).comp ht
    have e : Real.exp (-(1 / 12)) * (1 - p509_PL 0) = Real.exp (-(1 / 12)) := by
      unfold p509_PL
      norm_num
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    exact (p509_SA p N hp hN).1
  · filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    exact (p509_SA p N hp hN).2

theorem p509_stir : Filter.Tendsto (fun N : ℕ => ((2 * N).factorial : ℝ) / ((N.factorial : ℝ) * 2 ^ N)
      / (Real.sqrt 2 * (2 * (N : ℝ) / Real.exp 1) ^ N)) Filter.atTop (nhds 1) := by
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3 := (h1.comp h2).div h1 hpi
  rw [div_self hpi] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  show Stirling.stirlingSeq (2 * N) / Stirling.stirlingSeq N = _
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have e1 : Real.sqrt (2 * ((2 * N : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * (N : ℝ)) := by
    push_cast
    exact Real.sqrt_mul (by norm_num) _
  have e2 : (((2 * N : ℕ) : ℝ) / Real.exp 1) ^ (2 * N)
      = ((2 * (N : ℝ) / Real.exp 1) ^ N) ^ 2 := by
    push_cast
    exact pow_mul' _ 2 N
  have e3 : ((N : ℝ) / Real.exp 1) ^ N = (2 * (N : ℝ) / Real.exp 1) ^ N / 2 ^ N := by
    rw [← div_pow]
    congr 1
    field_simp
  have hB : 0 < (2 * (N : ℝ) / Real.exp 1) ^ N := pow_pos (div_pos (by positivity) (Real.exp_pos 1)) N
  have h2s : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [e1, e2, e3]
  generalize (2 * (N : ℝ) / Real.exp 1) ^ N = B at hB
  generalize Real.sqrt (2 * (N : ℝ)) = a at ha
  field_simp

noncomputable def p509_T (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(3 / 2) : ℝ) * (3 : ℝ) ^ ((n : ℝ) / 2 - 1)
    * Real.exp (Real.sqrt ((n : ℝ) / 3) - (n : ℝ) / 2 - 1 / 12) * (n : ℝ) ^ ((n : ℝ) / 2)

noncomputable def p509_R (N : ℕ) : ℝ :=
  ((2 * N).factorial : ℝ) / ((N.factorial : ℝ) * 2 ^ N) / (Real.sqrt 2 * (2 * (N : ℝ) / Real.exp 1) ^ N)

theorem p509_c2 : (2 : ℝ) ^ (-(3 / 2) : ℝ) = Real.sqrt 2 / 4 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : (2 : ℝ) ^ ((3 / 2) : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [Real.rpow_neg (by norm_num), h]
  apply inv_eq_of_mul_eq_one_right
  linear_combination (1 / 2) * hs

theorem p509_e2l (l : ℝ) : Real.exp (-(2 * l)) = ((Real.exp l)⁻¹) ^ 2 := by
  have h := Real.exp_nat_mul l 2
  push_cast at h
  rw [Real.exp_neg, h, inv_pow]

theorem p509_even (N : ℕ) (hN : 1 ≤ N) :
    (p509_w 3 (2 * N) : ℝ) / (6 * p509_T (2 * N))
      = p509_R N * (p509_S 0 N / p509_A 0 N)
        * (Real.exp (1 / 12) * (1 + Real.exp (-(2 * p509_l N)))) := by
  have hw : (p509_w 3 (2 * N) : ℝ)
      = ((2 * N).factorial : ℝ) * (3 / 2) ^ N / (N.factorial : ℝ) * p509_S 0 N :=
    p509_exact N 0 hN (by norm_num)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT : p509_T (2 * N) = Real.sqrt 2 / 4 * (3 ^ N / 3)
      * (Real.exp (p509_l N) / Real.exp 1 ^ N * Real.exp (-(1 / 12))) * (2 * (N : ℝ)) ^ N := by
    unfold p509_T
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have e1 : 2 * (N : ℝ) / 2 = (N : ℝ) := by ring
    have e2 : Real.sqrt (2 * (N : ℝ) / 3) = p509_l N := rfl
    have e3 : Real.exp (p509_l N - (N : ℝ) - 1 / 12)
        = Real.exp (p509_l N) / Real.exp 1 ^ N * Real.exp (-(1 / 12)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    rw [e1, e2, e3, p509_c2, Real.rpow_sub_one (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  have hAp := p509_A_pos 0 N hN
  have hEl := Real.exp_pos (p509_l N)
  have key : 1 + Real.exp (-(2 * p509_l N)) = 2 / Real.exp (p509_l N) * p509_A 0 N := by
    unfold p509_A
    rw [if_pos rfl, Real.cosh_eq, p509_e2l, Real.exp_neg]
    field_simp
  have hE12 : Real.exp (-(1 / 12 : ℝ)) = (Real.exp (1 / 12))⁻¹ := Real.exp_neg _
  have hR : p509_R N = ((2 * N).factorial : ℝ) / ((N.factorial : ℝ) * 2 ^ N)
      / (Real.sqrt 2 * ((2 * (N : ℝ)) ^ N / Real.exp 1 ^ N)) := by
    unfold p509_R
    rw [div_pow]
  have h32 : (3 / 2 : ℝ) ^ N = 3 ^ N / 2 ^ N := div_pow _ _ _
  rw [hw, hT, key, hE12, hR, h32]
  have hE1 := pow_pos (Real.exp_pos 1) N
  have hEt := Real.exp_pos (1 / 12 : ℝ)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD : 0 < (2 * (N : ℝ)) ^ N := pow_pos (by positivity) N
  have hF1 : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hF2 : 0 < ((2 * N).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * N)
  have h3 : 0 < (3 : ℝ) ^ N := by positivity
  have h2 : 0 < (2 : ℝ) ^ N := by positivity
  generalize Real.exp (p509_l N) = El at *
  generalize Real.exp 1 ^ N = EN at *
  generalize Real.exp (1 / 12) = Et at *
  generalize Real.sqrt 2 = s2 at *
  generalize (2 * (N : ℝ)) ^ N = D at *
  generalize ((2 * N).factorial : ℝ) = F2 at *
  generalize (N.factorial : ℝ) = F1 at *
  generalize (3 : ℝ) ^ N = P3 at *
  generalize (2 : ℝ) ^ N = P2 at *
  generalize p509_S 0 N = S at *
  generalize p509_A 0 N = A at *
  field_simp
  ring

theorem p509_odd (N : ℕ) (hN : 1 ≤ N) :
    (p509_w 3 (2 * N + 1) : ℝ) / (6 * p509_T (2 * N + 1))
      = p509_R N * (p509_S 1 N / p509_A 1 N) * (Real.exp (1 / 12) *
        ((2 * (N : ℝ)) ^ N / (2 * (N : ℝ) + 1) ^ N * Real.exp (1 / 2)
          * (Real.sqrt ((2 * (N : ℝ) + 1) / 3) / p509_l N)
          * (1 - Real.exp (-(2 * p509_l N)))
          * Real.exp (p509_l N - Real.sqrt ((2 * (N : ℝ) + 1) / 3)))) := by
  have hw : (p509_w 3 (2 * N + 1) : ℝ)
      = ((2 * N + 1).factorial : ℝ) * (3 / 2) ^ N / (N.factorial : ℝ) * p509_S 1 N :=
    p509_exact N 1 hN (le_refl 1)
  have hfac : ((2 * N + 1).factorial : ℝ) = (2 * (N : ℝ) + 1) * ((2 * N).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsn : Real.sqrt (2 * (N : ℝ) + 1) * Real.sqrt (2 * (N : ℝ) + 1) = 2 * (N : ℝ) + 1 :=
    Real.mul_self_sqrt hnn.le
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsnp : 0 < Real.sqrt (2 * (N : ℝ) + 1) := Real.sqrt_pos.mpr hnn
  have f3 : (3 : ℝ) ^ ((N : ℝ) - 1 / 2) = 3 ^ N * Real.sqrt 3 / 3 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      div_eq_div_iff hs3p.ne' (by norm_num)]
    linear_combination (-(3 : ℝ) ^ N) * hs3
  have fn : (2 * (N : ℝ) + 1) ^ ((N : ℝ) + 1 / 2)
      = (2 * (N : ℝ) + 1) ^ N * Real.sqrt (2 * (N : ℝ) + 1) := by
    rw [Real.rpow_add hnn, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have fl : Real.sqrt ((2 * (N : ℝ) + 1) / 3)
      = (2 * (N : ℝ) + 1) / (Real.sqrt 3 * Real.sqrt (2 * (N : ℝ) + 1)) := by
    rw [Real.sqrt_div hnn.le, div_eq_div_iff hs3p.ne' (mul_pos hs3p hsnp).ne']
    linear_combination Real.sqrt 3 * hsn
  have hT : p509_T (2 * N + 1) = Real.sqrt 2 / 4 * (3 ^ N * Real.sqrt 3 / 3)
      * (Real.exp (Real.sqrt ((2 * (N : ℝ) + 1) / 3)) / (Real.exp 1 ^ N * Real.exp (1 / 2))
        * Real.exp (-(1 / 12))) * ((2 * (N : ℝ) + 1) ^ N * Real.sqrt (2 * (N : ℝ) + 1)) := by
    unfold p509_T
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have e1 : (2 * (N : ℝ) + 1) / 2 - 1 = (N : ℝ) - 1 / 2 := by ring
    have e1' : (2 * (N : ℝ) + 1) / 2 = (N : ℝ) + 1 / 2 := by ring
    have e3 : Real.exp (Real.sqrt ((2 * (N : ℝ) + 1) / 3) - ((N : ℝ) + 1 / 2) - 1 / 12)
        = Real.exp (Real.sqrt ((2 * (N : ℝ) + 1) / 3)) / (Real.exp 1 ^ N * Real.exp (1 / 2))
          * Real.exp (-(1 / 12)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    rw [e1, e1', e3, p509_c2, f3, fn]
  have hl := p509_l_pos N hN
  have hAp := p509_A_pos 1 N hN
  have hEl := Real.exp_pos (p509_l N)
  have key : 1 - Real.exp (-(2 * p509_l N)) = 2 * p509_l N / Real.exp (p509_l N) * p509_A 1 N := by
    unfold p509_A
    rw [if_neg (by norm_num), Real.sinh_eq, p509_e2l, Real.exp_neg]
    field_simp
  have hE12 : Real.exp (-(1 / 12 : ℝ)) = (Real.exp (1 / 12))⁻¹ := Real.exp_neg _
  have hR : p509_R N = ((2 * N).factorial : ℝ) / ((N.factorial : ℝ) * 2 ^ N)
      / (Real.sqrt 2 * ((2 * (N : ℝ)) ^ N / Real.exp 1 ^ N)) := by
    unfold p509_R
    rw [div_pow]
  have h32 : (3 / 2 : ℝ) ^ N = 3 ^ N / 2 ^ N := div_pow _ _ _
  rw [hw, hfac, hT, key, Real.exp_sub, hE12, hR, h32]
  have hE1 := pow_pos (Real.exp_pos 1) N
  have hEt := Real.exp_pos (1 / 12 : ℝ)
  have hEh := Real.exp_pos (1 / 2 : ℝ)
  have hEl' := Real.exp_pos (Real.sqrt ((2 * (N : ℝ) + 1) / 3))
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD : 0 < (2 * (N : ℝ)) ^ N := pow_pos (by positivity) N
  have hDn : 0 < (2 * (N : ℝ) + 1) ^ N := pow_pos hnn N
  have hF1 : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hF2 : 0 < ((2 * N).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * N)
  have h3 : 0 < (3 : ℝ) ^ N := by positivity
  have h2 : 0 < (2 : ℝ) ^ N := by positivity
  generalize Real.exp (Real.sqrt ((2 * (N : ℝ) + 1) / 3)) = El' at *
  rw [fl]
  generalize Real.exp (p509_l N) = El at *
  generalize Real.exp 1 ^ N = EN at *
  generalize Real.exp (1 / 12) = Et at *
  generalize Real.exp (1 / 2) = Eh at *
  generalize Real.sqrt 2 = s2 at *
  generalize Real.sqrt 3 = s3 at *
  generalize Real.sqrt (2 * (N : ℝ) + 1) = sn at *
  generalize (2 * (N : ℝ)) ^ N = D at *
  generalize (2 * (N : ℝ) + 1) ^ N = Dn at *
  generalize ((2 * N).factorial : ℝ) = F2 at *
  generalize (N.factorial : ℝ) = F1 at *
  generalize (3 : ℝ) ^ N = P3 at *
  generalize (2 : ℝ) ^ N = P2 at *
  generalize p509_S 1 N = S at *
  generalize p509_A 1 N = A at *
  generalize p509_l N = l at *
  field_simp
  ring

theorem p509_glue (f : ℕ → ℝ) (c : ℝ)
    (h0 : Filter.Tendsto (fun N : ℕ => f (2 * N)) Filter.atTop (nhds c))
    (h1 : Filter.Tendsto (fun N : ℕ => f (2 * N + 1)) Filter.atTop (nhds c)) :
    Filter.Tendsto f Filter.atTop (nhds c) := by
  rw [Metric.tendsto_atTop] at h0 h1 ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := h0 ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  refine ⟨2 * (N0 + N1) + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · rw [hk]
    exact hN0 k (by omega)
  · rw [hk]
    exact hN1 k (by omega)

theorem p509_hexp : Filter.Tendsto (fun N : ℕ => Real.exp (-(2 * p509_l N))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop (by norm_num) p509_l_tendsto)

theorem p509_evenlim : Filter.Tendsto (fun N : ℕ => (p509_w 3 (2 * N) : ℝ) / (6 * p509_T (2 * N)))
    Filter.atTop (nhds 1) := by
  have hc : Filter.Tendsto (fun _ : ℕ => Real.exp (1 / 12)) Filter.atTop (nhds (Real.exp (1 / 12))) :=
    tendsto_const_nhds
  have h1' : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have h := (p509_stir.mul (p509_Slim 0 (by norm_num))).mul (hc.mul (h1'.add p509_hexp))
  have e : (1 : ℝ) * Real.exp (-(1 / 12)) * (Real.exp (1 / 12) * (1 + 0)) = 1 := by
    rw [one_mul, add_zero, mul_one, ← Real.exp_add]
    norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (p509_even N hN).symm

theorem p509_hpow : Filter.Tendsto (fun N : ℕ => (2 * (N : ℝ)) ^ N / (2 * (N : ℝ) + 1) ^ N * Real.exp (1 / 2))
    Filter.atTop (nhds 1) := by
  have h := ((Real.tendsto_one_add_div_pow_exp (1 / 2)).inv₀ (Real.exp_pos _).ne').mul_const
    (Real.exp (1 / 2))
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  show ((1 + 1 / 2 / (N : ℝ)) ^ N)⁻¹ * Real.exp (1 / 2) = _
  congr 1
  rw [← div_pow, ← inv_pow]
  congr 1
  field_simp

theorem p509_hrat : Filter.Tendsto (fun N : ℕ => Real.sqrt ((2 * (N : ℝ) + 1) / 3) / p509_l N)
    Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun N : ℕ => 1 + (1 / 2 : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  rw [add_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  show Real.sqrt (1 + 1 / 2 / (N : ℝ)) = Real.sqrt ((2 * (N : ℝ) + 1) / 3) / Real.sqrt (2 * (N : ℝ) / 3)
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

theorem p509_hdiff : Filter.Tendsto (fun N : ℕ => Real.exp (p509_l N - Real.sqrt ((2 * (N : ℝ) + 1) / 3)))
    Filter.atTop (nhds 1) := by
  have hup : Filter.Tendsto (fun N : ℕ => (1 / 3 : ℝ) * (p509_l N)⁻¹) Filter.atTop (nhds 0) := by
    have h := p509_l_tendsto.inv_tendsto_atTop.const_mul (1 / 3 : ℝ)
    rw [mul_zero] at h
    exact h
  have hd : Filter.Tendsto (fun N : ℕ => Real.sqrt ((2 * (N : ℝ) + 1) / 3) - p509_l N)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with N
      have h0 : Real.sqrt (2 * (N : ℝ) / 3) ≤ Real.sqrt ((2 * (N : ℝ) + 1) / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have e : p509_l N = Real.sqrt (2 * (N : ℝ) / 3) := rfl
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hl := p509_l_pos N hN
      have hsq := p509_l_sq N
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq' : Real.sqrt ((2 * (N : ℝ) + 1) / 3) ^ 2 = (2 * (N : ℝ) + 1) / 3 :=
        Real.sq_sqrt (by positivity)
      have h0 : Real.sqrt (2 * (N : ℝ) / 3) ≤ Real.sqrt ((2 * (N : ℝ) + 1) / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have e : p509_l N = Real.sqrt (2 * (N : ℝ) / 3) := rfl
      have hl' : 0 ≤ Real.sqrt ((2 * (N : ℝ) + 1) / 3) := Real.sqrt_nonneg _
      rw [← div_eq_mul_inv, le_div_iff₀ hl]
      nlinarith [mul_nonneg hl' (sub_nonneg.mpr (e ▸ h0))]
  have h2 := (Real.continuous_exp.tendsto (-0)).comp hd.neg
  rw [neg_zero, Real.exp_zero] at h2
  refine h2.congr' (Filter.Eventually.of_forall fun N => ?_)
  show Real.exp (-(Real.sqrt ((2 * (N : ℝ) + 1) / 3) - p509_l N)) = _
  congr 1
  ring

theorem p509_oddlim : Filter.Tendsto (fun N : ℕ => (p509_w 3 (2 * N + 1) : ℝ) / (6 * p509_T (2 * N + 1)))
    Filter.atTop (nhds 1) := by
  have hc : Filter.Tendsto (fun _ : ℕ => Real.exp (1 / 12)) Filter.atTop (nhds (Real.exp (1 / 12))) :=
    tendsto_const_nhds
  have h1' : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have h := (p509_stir.mul (p509_Slim 1 (le_refl 1))).mul
    (hc.mul (((p509_hpow.mul p509_hrat).mul (h1'.sub p509_hexp)).mul p509_hdiff))
  have e : (1 : ℝ) * Real.exp (-(1 / 12)) * (Real.exp (1 / 12) * (1 * 1 * (1 - 0) * 1)) = 1 := by
    rw [one_mul, sub_zero, mul_one, mul_one, mul_one, mul_one, ← Real.exp_add]
    norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (p509_odd N hN).symm

theorem p509_w1pos (n : ℕ) : 1 ≤ p509_w 1 n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans ih (p509_w1mono n)

theorem p509_small (n : ℕ) : 0 < (p509_w 3 n : ℝ) ∧
    (p509_w 1 n : ℝ) / (p509_w 3 n : ℝ) ≤ 3 / 2 * (2 / 3) ^ n ∧
    1 / (p509_w 3 n : ℝ) ≤ 3 / 2 * (2 / 3) ^ n := by
  have h := (p509_w13 n).1
  have h1 := p509_w1pos n
  have hp3 : 0 < p509_w 3 n := by
    rcases Nat.eq_zero_or_pos (p509_w 3 n) with h0 | h0
    · rw [h0, mul_zero] at h
      have hp : 0 < 2 * 3 ^ n * p509_w 1 n := by positivity
      omega
    · exact h0
  have hr : (2 : ℝ) * 3 ^ n * (p509_w 1 n : ℝ) ≤ 3 * 2 ^ n * (p509_w 3 n : ℝ) := by exact_mod_cast h
  have h1r : (1 : ℝ) ≤ (p509_w 1 n : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (p509_w 3 n : ℝ) := by exact_mod_cast hp3
  have hmain : (p509_w 1 n : ℝ) / (p509_w 3 n : ℝ) ≤ 3 / 2 * (2 / 3) ^ n := by
    have e : (3 / 2 : ℝ) * (2 / 3) ^ n * (p509_w 3 n : ℝ)
        = (3 * 2 ^ n * (p509_w 3 n : ℝ)) / (2 * 3 ^ n) := by
      rw [div_pow]
      field_simp
    rw [div_le_iff₀ hpos, e, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hpos, hmain, le_trans ?_ hmain⟩
  exact div_le_div_of_nonneg_right h1r hpos.le

theorem p509_asym : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) p509_T := by
  have hw3 : Filter.Tendsto (fun n : ℕ => (p509_w 3 n : ℝ) / (6 * p509_T n)) Filter.atTop (nhds 1) :=
    p509_glue _ 1 p509_evenlim p509_oddlim
  have hgeo : Filter.Tendsto (fun n : ℕ => (3 / 2 : ℝ) * (2 / 3) ^ n) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul (3 / 2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hs1 : Filter.Tendsto (fun n : ℕ => (p509_w 1 n : ℝ) / (p509_w 3 n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo
      (Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Filter.Eventually.of_forall fun n => (p509_small n).2.1)
  have hs2 : Filter.Tendsto (fun n : ℕ => 1 / (p509_w 3 n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo
      (Filter.Eventually.of_forall fun n => div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Filter.Eventually.of_forall fun n => (p509_small n).2.2)
  have h1' : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hall := hw3.mul ((h1'.sub (hs1.const_mul 3)).add (hs2.const_mul 2))
  have e : (1 : ℝ) * (1 - 3 * 0 + 2 * 0) = 1 := by norm_num
  rw [e] at hall
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine hall.congr' (Filter.Eventually.of_forall fun n => ?_)
  show _ = (a n : ℝ) / p509_T n
  have h6 := p509_six n
  have h6' : (a n : ℝ) = ((p509_w 3 n : ℝ) - 3 * (p509_w 1 n : ℝ) + 2) / 6 := by
    have h7 : 6 * (a n : ℝ) = (p509_w 3 n : ℝ) - 3 * (p509_w 1 n : ℝ) + 2 := by exact_mod_cast h6
    linarith
  have hpos := (p509_small n).1
  rw [h6', div_mul_eq_mul_div, div_div]
  congr 1
  field_simp

end OeisA267840Corrected

open OMA.S_oeis_a267840 OeisA267840Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a267840.main := by
  exact ⟨p509_rec, p509_egfmain, p509_asym⟩
