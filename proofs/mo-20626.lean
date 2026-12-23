import OMAStatements.S_mo_20626

import Mathlib

/-!
# MathOverflow 20626 with 0 included in the statistic: the signed sum over descent classes of B_n

Signed permutations are extended to odd permutations of ℤ; the sInf length equals the number of inversions plus the
number of pairs i ≤ j with w(i) + w(j) < 0, so i is a right descent iff w(i) > w(i+1) (with w(0) = 0) and (-1)^length
is multiplicative. For m = max I write w = u·v with v in B_m and u increasing on 0..m. Swapping the values k, k+1 of v
for the least k whose positions have equal parity is a sign-reversing involution preserving the statistic and the
descents; on the remaining v the statistic is additive, which gives A_I(n) = A_{m}(n)·A_{I∖m}(m). For one-element I,
removing the largest value gives a three-term recursion with closed forms proved by induction on n. An induction over
the sorted list of I matches the foldl in alphaDenom.
-/

namespace Mo20626Corrected
open OMA.S_mo_20626

lemma perm_aia (σ : Equiv.Perm ℤ) (x : ℤ) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

lemma perm_iaa (σ : Equiv.Perm ℤ) (x : ℤ) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

/-- Odd permutations of the integers fixing everything outside `[-n, n]`. -/
def BZ (n : ℕ) (σ : Equiv.Perm ℤ) : Prop :=
  (∀ x, σ (-x) = -σ x) ∧ ∀ x : ℤ, (x < -(n : ℤ) ∨ (n : ℤ) < x) → σ x = x

lemma BZ.zero {n : ℕ} {σ : Equiv.Perm ℤ} (h : BZ n σ) : σ 0 = 0 := by
  have := h.1 0
  rw [neg_zero] at this
  omega

lemma BZ.one (n : ℕ) : BZ n 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma BZ.mul {n : ℕ} {σ τ : Equiv.Perm ℤ} (h : BZ n σ) (k : BZ n τ) : BZ n (σ * τ) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, k.1, h.1]
  · rw [Equiv.Perm.mul_apply, k.2 x hx, h.2 x hx]

lemma BZ.inv {n : ℕ} {σ : Equiv.Perm ℤ} (h : BZ n σ) : BZ n σ⁻¹ := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [Equiv.Perm.inv_eq_iff_eq, h.1, perm_aia]
  · rw [Equiv.Perm.inv_eq_iff_eq, h.2 x hx]

lemma BZ.mono {m n : ℕ} (hmn : m ≤ n) {σ : Equiv.Perm ℤ} (h : BZ m σ) : BZ n σ :=
  ⟨h.1, fun x hx => h.2 x (by omega)⟩

lemma BZ.bd {n : ℕ} {σ : Equiv.Perm ℤ} (h : BZ n σ) {x : ℤ} (hx : -(n : ℤ) ≤ x ∧ x ≤ n) :
    -(n : ℤ) ≤ σ x ∧ σ x ≤ n := by
  by_contra hc
  have h1 := σ.injective (h.2 (σ x) (by omega))
  omega

lemma BZ.bd_iff {n : ℕ} {σ : Equiv.Perm ℤ} (h : BZ n σ) (x : ℤ) :
    (-(n : ℤ) ≤ x ∧ x ≤ n) ↔ (-(n : ℤ) ≤ σ x ∧ σ x ≤ n) := by
  refine ⟨h.bd, fun hx => ?_⟩
  have := h.inv.bd hx
  rwa [perm_iaa] at this

/-- Inversions of an element of `BZ n` lie inside `[-n, n]`. -/
lemma BZ.inv_bd {n : ℕ} {σ : Equiv.Perm ℤ} (h : BZ n σ) {x y : ℤ} (hxy : x < y) (hs : σ y < σ x) :
    (-(n : ℤ) ≤ x ∧ x ≤ n) ∧ (-(n : ℤ) ≤ y ∧ y ≤ n) := by
  by_contra hc
  by_cases hx : -(n : ℤ) ≤ x ∧ x ≤ n
  · have h1 := h.bd hx
    have h2 := h.2 y (by omega)
    omega
  · have h1 := h.2 x (by omega)
    by_cases hy : -(n : ℤ) ≤ y ∧ y ≤ n
    · have h2 := h.bd hy
      omega
    · have h2 := h.2 y (by omega)
      omega

/-- The extension of a signed permutation by the identity. -/
noncomputable def phi (n : ℕ) (w : SignedPerm n) : Equiv.Perm ℤ :=
  Equiv.Perm.ofSubtype (w.1 : Equiv.Perm {x : ℤ // x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0})

lemma phi_coe (n : ℕ) (w : SignedPerm n) (x : SignedIdx n) : phi n w x.1 = (w.1 x).1 :=
  Equiv.Perm.ofSubtype_apply_coe _ _

lemma phi_out (n : ℕ) (w : SignedPerm n) (x : ℤ) (hx : x ∉ (Finset.Icc (-(n : ℤ)) n).erase 0) :
    phi n w x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

lemma phi_mul (n : ℕ) (v w : SignedPerm n) : phi n (v * w) = phi n v * phi n w := by
  unfold phi
  rw [Subgroup.coe_mul, map_mul]

lemma phi_one (n : ℕ) : phi n 1 = 1 := by
  unfold phi
  rw [Subgroup.coe_one, map_one]

lemma phi_inj (n : ℕ) : Function.Injective (phi n) := by
  intro v w h
  exact Subtype.ext (Equiv.Perm.ofSubtype_injective h)

lemma phi_BZ (n : ℕ) (w : SignedPerm n) : BZ n (phi n w) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0
    · have h1 := phi_coe n w ⟨x, hx⟩
      have h2 := phi_coe n w (negIdx ⟨x, hx⟩)
      have h3 := w.2 ⟨x, hx⟩
      rw [h3, ← h1] at h2
      exact h2
    · rw [phi_out n w x hx, phi_out]
      simp only [Finset.mem_erase, Finset.mem_Icc] at hx ⊢
      omega
  · apply phi_out
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega

lemma phi_surj (n : ℕ) (σ : Equiv.Perm ℤ) (h : BZ n σ) : ∃ w, phi n w = σ := by
  have h1 : ∀ x, σ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0 ↔ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0 := by
    intro x
    simp only [Finset.mem_erase, Finset.mem_Icc]
    rw [← h.bd_iff x]
    have : σ x = 0 ↔ x = 0 := by
      constructor
      · intro hx
        exact σ.injective (hx.trans h.zero.symm)
      · rintro rfl
        exact h.zero
    rw [Ne, this]
  refine ⟨⟨σ.subtypePerm h1, fun a => ?_⟩, ?_⟩
  · exact h.1 a.1
  · refine Equiv.Perm.ofSubtype_subtypePerm h1 (fun x hx => ?_)
    simp only [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨fun h0 => hx (by rw [h0, h.zero]), ?_⟩
    by_contra hc
    exact hx (h.2 x (by omega))

/-- The finite set of all elements of `BZ n`. -/
noncomputable def FB (n : ℕ) : Finset (Equiv.Perm ℤ) := (Set.finite_range (phi n)).toFinset

lemma mem_FB {n : ℕ} {σ : Equiv.Perm ℤ} : σ ∈ FB n ↔ BZ n σ := by
  unfold FB
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨w, rfl⟩
    exact phi_BZ n w
  · intro h
    exact phi_surj n σ h

/-- Values of the Coxeter generators on the integers. -/
def sv (i : ℕ) (x : ℤ) : ℤ :=
  if i = 0 then (if x = 1 then -1 else if x = -1 then 1 else x)
  else if x = i then i + 1 else if x = i + 1 then i else if x = -i then -(i + 1)
  else if x = -(i + 1) then -i else x

lemma sv_sv (i : ℕ) (x : ℤ) : sv i (sv i x) = x := by
  unfold sv
  by_cases hi : i = 0
  · by_cases h1 : x = 1
    · subst h1 hi
      rfl
    · by_cases h2 : x = -1
      · subst h2 hi
        rfl
      · simp only [if_pos hi, if_neg h1, if_neg h2]
  · simp only [if_neg hi]
    split_ifs <;> omega

/-- The Coxeter generators as permutations of the integers. -/
def SS (i : ℕ) : Equiv.Perm ℤ := ⟨sv i, sv i, sv_sv i, sv_sv i⟩

lemma SS_apply (i : ℕ) (x : ℤ) : SS i x = sv i x := rfl

lemma SS_SS (i : ℕ) : SS i * SS i = 1 := Equiv.ext (sv_sv i)

lemma SS_inv (i : ℕ) : (SS i)⁻¹ = SS i := rfl

lemma BZ_SS {n i : ℕ} (hi : i < n) : BZ n (SS i) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [SS_apply, SS_apply]
    unfold sv
    by_cases hi : i = 0
    · simp only [if_pos hi]
      split_ifs <;> omega
    · simp only [if_neg hi]
      split_ifs <;> omega
  · rw [SS_apply]
    unfold sv
    split_ifs <;> omega

lemma phi_gen (n : ℕ) (i : Fin n) : phi n (gen n i) = SS i.1 := by
  ext x
  have hi := i.2
  by_cases hx : x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0
  · rw [phi_coe n (gen n i) ⟨x, hx⟩]
    rfl
  · rw [phi_out n _ x hx, SS_apply]
    simp only [Finset.mem_erase, Finset.mem_Icc] at hx
    unfold sv
    split_ifs <;> omega

/-- Combinatorial length. -/
noncomputable def NN (n : ℕ) (σ : Equiv.Perm ℤ) : ℕ :=
  ((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card +
  ((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter fun p => p.1 ≤ p.2 ∧ σ p.1 + σ p.2 < 0).card

lemma NN_cast (n : ℕ) (σ : Equiv.Perm ℤ) : (NN n σ : ℤ) =
    ∑ p ∈ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n,
      ((if p.1 < p.2 ∧ σ p.2 < σ p.1 then (1 : ℤ) else 0) +
        (if p.1 ≤ p.2 ∧ σ p.1 + σ p.2 < 0 then (1 : ℤ) else 0)) := by
  unfold NN
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  push_cast
  rfl

lemma NN_mono {m n : ℕ} (hmn : m ≤ n) {σ : Equiv.Perm ℤ} (h : BZ m σ) : NN n σ = NN m σ := by
  unfold NN
  congr 2
  · ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := h.inv_bd h2 h3
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      omega
  · ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := h.inv_bd (x := -x) (y := y) (by omega) (by rw [h.1]; omega)
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      omega

lemma NN_zero_gen {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm ℤ} (h : BZ n σ) :
    (NN n (σ * SS 0) : ℤ) = NN n σ + if σ 0 < σ (0 + 1) then 1 else -1 := by
  have h0 := h.zero
  have h1 : σ (0 + 1) ≠ 0 := by
    intro hc
    have := σ.injective (hc.trans h0.symm)
    omega
  have hm := h.1 1
  have key : ∀ p ∈ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n,
      ((if p.1 < p.2 ∧ (σ * SS 0) p.2 < (σ * SS 0) p.1 then (1 : ℤ) else 0) +
        (if p.1 ≤ p.2 ∧ (σ * SS 0) p.1 + (σ * SS 0) p.2 < 0 then (1 : ℤ) else 0)) =
      ((if p.1 < p.2 ∧ σ p.2 < σ p.1 then (1 : ℤ) else 0) +
        (if p.1 ≤ p.2 ∧ σ p.1 + σ p.2 < 0 then (1 : ℤ) else 0)) +
      (if p = ((1 : ℤ), (1 : ℤ)) then (if σ 0 < σ (0 + 1) then 1 else -1) else 0) := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Equiv.Perm.mul_apply, SS_apply, Prod.mk.injEq]
    rw [zero_add] at h1 ⊢
    have e : ∀ z : ℤ, 1 < z → sv 0 z = z := by
      intro z hz
      unfold sv
      split_ifs <;> omega
    have e1 : sv 0 1 = -1 := rfl
    rcases eq_or_lt_of_le hp.1.1 with hx | hx
    · subst hx
      rcases eq_or_lt_of_le hp.2.1 with hy | hy
      · subst hy
        simp only [e1, hm, h0, and_self, if_true]
        split_ifs <;> omega
      · simp only [e1, e y hy, hm]
        split_ifs <;> omega
    · rcases eq_or_lt_of_le hp.2.1 with hy | hy
      · subst hy
        simp only [e1, e x hx, hm]
        split_ifs <;> omega
      · simp only [e x hx, e y hy]
        split_ifs <;> omega
  rw [NN_cast, NN_cast, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (by simp only [Finset.mem_product, Finset.mem_Icc]; omega)]

lemma sum_reindex {S : Finset ℤ} (s : Equiv.Perm ℤ) (hs : ∀ x, x ∈ S ↔ s x ∈ S) (f : ℤ × ℤ → ℤ) :
    ∑ p ∈ S ×ˢ S, f (s p.1, s p.2) = ∑ p ∈ S ×ˢ S, f p := by
  refine Finset.sum_equiv (Equiv.prodCongr s s) ?_ ?_
  · rintro ⟨x, y⟩
    simp only [Finset.mem_product, Equiv.prodCongr_apply, Prod.map]
    rw [← hs x, ← hs y]
  · rintro ⟨x, y⟩ _
    rfl

lemma NN_succ_gen {n i : ℕ} (hi : i < n) (hi0 : i ≠ 0) (σ : Equiv.Perm ℤ) :
    (NN n (σ * SS i) : ℤ) = NN n σ + if σ i < σ (i + 1) then 1 else -1 := by
  have hne : σ i ≠ σ (i + 1) := fun hc => by
    have := σ.injective hc
    omega
  have hS : ∀ x, x ∈ Finset.Icc (1 : ℤ) n ↔ SS i x ∈ Finset.Icc (1 : ℤ) n := by
    intro x
    simp only [Finset.mem_Icc, SS_apply]
    unfold sv
    simp only [if_neg hi0]
    split_ifs <;> omega
  have hss : ∀ x, SS i (SS i x) = x := sv_sv i
  have key : ∀ p ∈ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n,
      ((if SS i p.1 < SS i p.2 ∧ σ p.2 < σ p.1 then (1 : ℤ) else 0) +
        (if SS i p.1 ≤ SS i p.2 ∧ σ p.1 + σ p.2 < 0 then (1 : ℤ) else 0)) =
      ((if p.1 < p.2 ∧ σ p.2 < σ p.1 then (1 : ℤ) else 0) +
        (if p.1 ≤ p.2 ∧ σ p.1 + σ p.2 < 0 then (1 : ℤ) else 0)) +
      ((if p = ((i : ℤ), (i : ℤ) + 1) then
        (-(if σ (i + 1) < σ i then 1 else 0) - (if σ i + σ (i + 1) < 0 then 1 else 0)) else 0) +
       (if p = ((i : ℤ) + 1, (i : ℤ)) then
        ((if σ i < σ (i + 1) then 1 else 0) + (if σ i + σ (i + 1) < 0 then 1 else 0)) else 0)) := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Prod.mk.injEq]
    by_cases h1 : x = i ∧ y = (i : ℤ) + 1
    · obtain ⟨rfl, rfl⟩ := h1
      have e1 : SS i (i : ℤ) = i + 1 := by
        rw [SS_apply]; unfold sv; rw [if_neg hi0, if_pos rfl]
      have e2 : SS i ((i : ℤ) + 1) = i := by rw [← e1, hss]
      simp only [e1, e2, and_self, if_true]
      split_ifs <;> omega
    · by_cases h2 : x = (i : ℤ) + 1 ∧ y = i
      · obtain ⟨rfl, rfl⟩ := h2
        have e1 : SS i (i : ℤ) = i + 1 := by
          rw [SS_apply]; unfold sv; rw [if_neg hi0, if_pos rfl]
        have e2 : SS i ((i : ℤ) + 1) = i := by rw [← e1, hss]
        simp only [e1, e2, and_self, if_true]
        split_ifs <;> omega
      · have h3 : (SS i x < SS i y ↔ x < y) ∧ (SS i x ≤ SS i y ↔ x ≤ y) := by
          rw [SS_apply, SS_apply]
          unfold sv
          simp only [if_neg hi0]
          split_ifs <;> omega
        simp only [h3.1, h3.2, if_neg h1, if_neg h2, add_zero]
  have hm1 : ((i : ℤ), (i : ℤ) + 1) ∈ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n := by
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hm2 : ((i : ℤ) + 1, (i : ℤ)) ∈ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n := by
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  rw [NN_cast, NN_cast, ← sum_reindex (SS i) hS]
  simp only [Equiv.Perm.mul_apply, hss]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib (f := fun p => if p = ((i : ℤ), (i : ℤ) + 1) then _ else _),
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hm1, if_pos hm2]
  split_ifs <;> omega

lemma NN_gen {n i : ℕ} (hi : i < n) {σ : Equiv.Perm ℤ} (h : BZ n σ) :
    (NN n (σ * SS i) : ℤ) = NN n σ + if σ i < σ (i + 1) then 1 else -1 := by
  by_cases h0 : i = 0
  · subst h0
    exact NN_zero_gen hi h
  · exact NN_succ_gen hi h0 σ

lemma NN_one (n : ℕ) : NN n 1 = 0 := by
  unfold NN
  rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr]
  · rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc, Equiv.Perm.one_apply] at hp ⊢
    omega
  · rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ _
    simp only [Equiv.Perm.one_apply]
    omega

/-- Increasing steps give a monotone function on `[0, m]`. -/
lemma mono_of_steps {m : ℕ} {σ : Equiv.Perm ℤ} (hs : ∀ i : ℕ, i < m → σ i < σ (i + 1)) :
    ∀ d a : ℕ, a + d ≤ m → σ a + d ≤ σ ((a : ℤ) + d) := by
  intro d
  induction d with
  | zero =>
    intro a _
    simp
  | succ d ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 := hs (a + d) (by omega)
    have e : (a : ℤ) + ((d + 1 : ℕ) : ℤ) = a + d + 1 := by
      push_cast
      ring
    rw [e]
    push_cast at h2 ⊢
    omega

lemma eq_one_of_steps {n : ℕ} {σ : Equiv.Perm ℤ} (h : BZ n σ)
    (hs : ∀ i : ℕ, i < n → σ i < σ (i + 1)) : σ = 1 := by
  have h1 : ∀ x : ℕ, x ≤ n → σ x = x := by
    intro x hx
    have a1 := mono_of_steps hs x 0 (by omega)
    have a2 := mono_of_steps hs (n - x) x (by omega)
    have a3 := h.bd (x := (n : ℤ)) (by omega)
    have e : (x : ℤ) + ((n - x : ℕ) : ℤ) = n := by omega
    rw [e] at a2
    have a0 := h.zero
    simp only [Nat.cast_zero, zero_add] at a1
    omega
  ext x
  rw [Equiv.Perm.one_apply]
  by_cases hx : x < -(n : ℤ) ∨ (n : ℤ) < x
  · exact h.2 x hx
  · rcases le_total 0 x with h0 | h0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact h1 k (by omega)
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (a := -x) (by omega)
      have h2 := h1 k (by omega)
      have h3 := h.1 (-x)
      rw [neg_neg, hk, h2] at h3
      omega

lemma step_ne (σ : Equiv.Perm ℤ) (i : ℕ) : σ i ≠ σ (i + 1) := fun hc => by
  have := σ.injective hc
  omega

/-- Induction over `BZ n` by right multiplication by generators. -/
lemma BZ_word {n : ℕ} : ∀ (k : ℕ) (σ : Equiv.Perm ℤ), BZ n σ → NN n σ = k →
    ∃ ws : List (Fin n), ws.length = k ∧ (ws.map fun i => SS i.1).prod = σ := by
  intro k
  induction k with
  | zero =>
    intro σ h hk
    refine ⟨[], rfl, ?_⟩
    rw [List.map_nil, List.prod_nil]
    symm
    apply eq_one_of_steps h
    intro i hi
    by_contra hc
    have h1 := NN_gen hi h
    rw [if_neg hc] at h1
    omega
  | succ k ih =>
    intro σ h hk
    by_cases hd : ∀ i : ℕ, i < n → σ i < σ (i + 1)
    · have h1 := eq_one_of_steps h hd
      rw [h1, NN_one] at hk
      omega
    · push Not at hd
      obtain ⟨i, hi, hd⟩ := hd
      have h1 := NN_gen hi h
      rw [if_neg (by omega)] at h1
      obtain ⟨ws, h2, h3⟩ := ih (σ * SS i) (h.mul (BZ_SS hi)) (by omega)
      refine ⟨ws ++ [⟨i, hi⟩], by simp [h2], ?_⟩
      rw [List.map_append, List.prod_append, h3]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, SS_SS, mul_one]

lemma phi_word (n : ℕ) (ws : List (Fin n)) :
    phi n (ws.map (gen n)).prod = (ws.map fun i => SS i.1).prod := by
  induction ws with
  | nil => exact phi_one n
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, phi_mul, ih, phi_gen, List.map_cons, List.prod_cons]

lemma NN_word_le (n : ℕ) (ws : List (Fin n)) :
    NN n (ws.map fun i => SS i.1).prod ≤ ws.length := by
  induction ws using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.prod_nil, NN_one]
    exact Nat.zero_le _
  | append_singleton l a ih =>
    rw [List.map_append, List.prod_append, List.length_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil]
    have hb : BZ n (l.map fun i => SS i.1).prod := by
      rw [← phi_word]
      exact phi_BZ n _
    have h1 := NN_gen a.2 hb
    split_ifs at h1 <;> omega

theorem coxeterLength_eq (n : ℕ) (w : SignedPerm n) : coxeterLength n w = NN n (phi n w) := by
  unfold coxeterLength
  have hmem : NN n (phi n w) ∈
      { k : ℕ | ∃ ws : List (Fin n), ws.length = k ∧ (ws.map (gen n)).prod = w } := by
    obtain ⟨ws, h1, h2⟩ := BZ_word _ (phi n w) (phi_BZ n w) rfl
    refine ⟨ws, h1, phi_inj n ?_⟩
    rw [phi_word, h2]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · obtain ⟨ws, h1, h2⟩ := Nat.sInf_mem ⟨_, hmem⟩
    rw [← h1]
    refine le_trans (le_of_eq ?_) (NN_word_le n ws)
    rw [← phi_word, h2]

theorem descent_iff (n : ℕ) (w : SignedPerm n) (i : Fin n) :
    coxeterLength n (w * gen n i) < coxeterLength n w ↔
      phi n w ((i.1 : ℤ) + 1) < phi n w (i.1 : ℤ) := by
  rw [coxeterLength_eq, coxeterLength_eq, phi_mul, phi_gen]
  have h1 := NN_gen i.2 (phi_BZ n w)
  have h2 := step_ne (phi n w) i.1
  split_ifs at h1 <;> omega

/-- The sign character. -/
noncomputable def chi (n : ℕ) (σ : Equiv.Perm ℤ) : ℤ := (-1) ^ NN n σ

lemma chi_one (n : ℕ) : chi n 1 = 1 := by
  unfold chi
  rw [NN_one, pow_zero]

lemma chi_mono {m n : ℕ} (hmn : m ≤ n) {σ : Equiv.Perm ℤ} (h : BZ m σ) : chi n σ = chi m σ := by
  unfold chi
  rw [NN_mono hmn h]

lemma chi_gen {n i : ℕ} (hi : i < n) {σ : Equiv.Perm ℤ} (h : BZ n σ) :
    chi n (σ * SS i) = -chi n σ := by
  have h1 := NN_gen hi h
  unfold chi
  split_ifs at h1
  · have h2 : NN n (σ * SS i) = NN n σ + 1 := by omega
    rw [h2, pow_succ]
    ring
  · have h2 : NN n σ = NN n (σ * SS i) + 1 := by omega
    rw [h2, pow_succ]
    ring

lemma chi_mul {n : ℕ} {σ τ : Equiv.Perm ℤ} (h : BZ n σ) (k : BZ n τ) :
    chi n (σ * τ) = chi n σ * chi n τ := by
  obtain ⟨ws, hl, h2⟩ := BZ_word _ τ k rfl
  clear hl
  subst h2
  clear k
  induction ws using List.reverseRecOn with
  | nil => rw [List.map_nil, List.prod_nil, mul_one, chi_one, mul_one]
  | append_singleton l a ih =>
    rw [List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hb : BZ n (l.map fun i => SS i.1).prod := by
      rw [← phi_word]
      exact phi_BZ n _
    rw [← mul_assoc, chi_gen a.2 (h.mul hb), chi_gen a.2 hb, ih]
    ring

lemma chi_SS {n i : ℕ} (hi : i < n) : chi n (SS i) = -1 := by
  have := chi_gen hi (BZ.one n)
  rwa [one_mul, chi_one] at this

/-- Number of inversions in `[-n, n]` between positions of different colours. -/
noncomputable def LL (n : ℕ) (c : ℤ → ℤ) (σ : Equiv.Perm ℤ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun p =>
    p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ c p.1 ≠ c p.2).card

lemma LL_cast (n : ℕ) (c : ℤ → ℤ) (σ : Equiv.Perm ℤ) : (LL n c σ : ℤ) =
    ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
      (if p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ c p.1 ≠ c p.2 then (1 : ℤ) else 0) := by
  unfold LL
  rw [Finset.sum_boole]

lemma LL_mono {m n : ℕ} (hmn : m ≤ n) (c : ℤ → ℤ) {σ : Equiv.Perm ℤ} (h : BZ m σ) :
    LL n c σ = LL m c σ := by
  unfold LL
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have := h.inv_bd h2 h3
    exact ⟨by omega, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, h3⟩

lemma LL_one (n : ℕ) (c : ℤ → ℤ) : LL n c 1 = 0 := by
  unfold LL
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ _
  simp only [Equiv.Perm.one_apply]
  rintro ⟨h1, h2, _⟩
  omega

lemma LL_even {n : ℕ} {c : ℤ → ℤ} (hc : ∀ x, c (-x) = c x) {σ : Equiv.Perm ℤ} (h : BZ n σ) :
    ∃ k, LL n c σ = 2 * k := by
  refine ⟨((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun p =>
    0 < p.1 + p.2 ∧ p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ c p.1 ≠ c p.2).card, ?_⟩
  have h2 : ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun p =>
      p.1 + p.2 < 0 ∧ p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ c p.1 ≠ c p.2).card =
      ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun p =>
      0 < p.1 + p.2 ∧ p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ c p.1 ≠ c p.2).card := by
    refine Finset.card_nbij' (fun p => (-p.2, -p.1)) (fun p => (-p.2, -p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_Icc, hc, h.1] at hp ⊢
      exact ⟨by omega, by omega, by omega, by omega, fun e => hp.2.2.2.2 e.symm⟩
    · rintro ⟨x, y⟩ hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_Icc, hc, h.1] at hp ⊢
      exact ⟨by omega, by omega, by omega, by omega, fun e => hp.2.2.2.2 e.symm⟩
    · rintro ⟨x, y⟩ _
      simp only [neg_neg]
    · rintro ⟨x, y⟩ _
      simp only [neg_neg]
  rw [two_mul]
  nth_rewrite 2 [← h2]
  unfold LL
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : x + y ≠ 0 := by
        intro h0
        have : x = -y := by omega
        subst this
        exact h4.2.2 (hc y)
      rcases lt_or_gt_of_ne h5 with h6 | h6
      · exact Or.inr ⟨h3, h6, h4⟩
      · exact Or.inl ⟨h3, h6, h4⟩
    · rintro (⟨h3, _, h4⟩ | ⟨h3, _, h4⟩)
      · exact ⟨h3, h4⟩
      · exact ⟨h3, h4⟩
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h3 h4
    simp only [Finset.mem_filter] at h3 h4
    omega

/-- Parity colouring. -/
def par (x : ℤ) : ℤ := x % 2

lemma par_neg (x : ℤ) : par (-x) = par x := by
  unfold par
  omega

lemma mono_sym {n m : ℕ} {u : Equiv.Perm ℤ} (h : BZ n u)
    (hs : ∀ i : ℕ, i < m → u i < u (i + 1)) :
    ∀ x y : ℤ, -(m : ℤ) ≤ x → x < y → y ≤ m → u x < u y := by
  have h0 := h.zero
  have hpos : ∀ x y : ℤ, 0 ≤ x → x < y → y ≤ m → u x < u y := by
    intro x y hx hxy hy
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (a := y) (by omega)
    have h1 := mono_of_steps hs (b - a) a (by omega)
    have e : (a : ℤ) + ((b - a : ℕ) : ℤ) = b := by omega
    rw [e] at h1
    omega
  have hz : ∀ y : ℤ, 0 ≤ y → y ≤ m → 0 ≤ u y := by
    intro y h1 h2
    rcases eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3, h0]
    · have := hpos 0 y le_rfl h3 h2
      omega
  intro x y hx hxy hy
  by_cases hx0 : 0 ≤ x
  · exact hpos x y hx0 hxy hy
  · have e1 := h.1 (-x)
    rw [neg_neg] at e1
    have h1 := hpos 0 (-x) le_rfl (by omega) (by omega)
    by_cases hy0 : 0 ≤ y
    · have h2 := hz y hy0 hy
      omega
    · have e2 := h.1 (-y)
      rw [neg_neg] at e2
      have h2 := hpos (-y) (-x) (by omega) (by omega) (by omega)
      omega

lemma mono_sym_iff {n m : ℕ} {u : Equiv.Perm ℤ} (h : BZ n u)
    (hs : ∀ i : ℕ, i < m → u i < u (i + 1)) {x y : ℤ} (hx : -(m : ℤ) ≤ x ∧ x ≤ m)
    (hy : -(m : ℤ) ≤ y ∧ y ≤ m) : u x < u y ↔ x < y := by
  constructor
  · intro h1
    by_contra hc
    rcases eq_or_lt_of_le (not_lt.mp hc) with h2 | h2
    · rw [h2] at h1
      omega
    · have := mono_sym h hs y x hy.1 h2 hx.2
      omega
  · intro h1
    exact mono_sym h hs x y hx.1 h1 hy.2

lemma sv_lt (k : ℕ) (a b : ℤ) : (sv k a < sv k b ↔ a < b) ∨ (a = k ∧ b = k + 1) ∨
    (b = k ∧ a = k + 1) ∨ (a = -k ∧ b = -(k + 1)) ∨ (b = -k ∧ a = -(k + 1)) ∨
    (k = 0 ∧ ((a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1))) := by
  unfold sv
  by_cases hk : k = 0
  · simp only [if_pos hk]
    split_ifs <;> omega
  · simp only [if_neg hk]
    split_ifs <;> omega

lemma par_inv_sv {m k : ℕ} {v : Equiv.Perm ℤ} (hv : BZ m v)
    (hp : par (v⁻¹ (k : ℤ)) = par (v⁻¹ ((k : ℤ) + 1))) (z : ℤ) :
    par (v⁻¹ (SS k z)) = par (v⁻¹ z) := by
  have hn : ∀ z, par (v⁻¹ (-z)) = par (v⁻¹ z) := fun z => by rw [hv.inv.1, par_neg]
  rw [SS_apply]
  unfold sv
  by_cases hk : k = 0
  · simp only [if_pos hk]
    split_ifs with h1 h2
    · rw [h1, hn]
    · rw [h2, hn]
    · rfl
  · simp only [if_neg hk]
    split_ifs with h1 h2 h3 h4
    · rw [h1, hp]
    · rw [h2, hp]
    · rw [h3, hn, hn, hp]
    · rw [h4, hn, hn, hp]
    · rfl

lemma LL_swap {n m k : ℕ} (hmn : m ≤ n) (hk : k < m) {u v : Equiv.Perm ℤ} (hu : BZ n u)
    (hs : ∀ i : ℕ, i < m → u i < u (i + 1)) (hv : BZ m v)
    (hp : par (v⁻¹ (k : ℤ)) = par (v⁻¹ ((k : ℤ) + 1))) :
    LL n par (u * (SS k * v)) = LL n par (u * v) := by
  have hSk : BZ m (SS k) := BZ_SS hk
  obtain ⟨s, hsdef⟩ : ∃ s, s = v⁻¹ * (SS k * v) := ⟨_, rfl⟩
  have hsB : BZ m s := by rw [hsdef]; exact hv.inv.mul (hSk.mul hv)
  have hsn : BZ n s := hsB.mono hmn
  have hvs : ∀ x, v (s x) = SS k (v x) := by
    intro x
    rw [hsdef, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, perm_aia]
  have hsp : ∀ x, par (s x) = par x := by
    intro x
    have := par_inv_sv hv hp (v x)
    rw [perm_iaa] at this
    rw [hsdef, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]
  have hSS : ∀ x, SS k (SS k x) = x := sv_sv k
  have hord : ∀ x y, par x ≠ par y → ((s x < s y ↔ x < y) ∨
      (u (SS k (v y)) < u (SS k (v x)) ↔ u (v y) < u (v x))) := by
    intro x y hxy
    by_cases hx : -(m : ℤ) ≤ x ∧ x ≤ m
    · by_cases hy : -(m : ℤ) ≤ y ∧ y ≤ m
      · right
        rw [mono_sym_iff hu hs (hv.bd hy) (hv.bd hx),
          mono_sym_iff hu hs (hSk.bd (hv.bd hy)) (hSk.bd (hv.bd hx)), SS_apply, SS_apply]
        have hn : ∀ z, par (v⁻¹ (-z)) = par (v⁻¹ z) := fun z => by rw [hv.inv.1, par_neg]
        have hxy' : par (v⁻¹ (v x)) ≠ par (v⁻¹ (v y)) := by
          rwa [perm_iaa, perm_iaa]
        rcases sv_lt k (v y) (v x) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact h
        · rw [h1, h2] at hxy'
          exact absurd hp.symm hxy'
        · rw [h1, h2] at hxy'
          exact absurd hp hxy'
        · rw [h1, h2, hn, hn] at hxy'
          exact absurd hp.symm hxy'
        · rw [h1, h2, hn, hn] at hxy'
          exact absurd hp hxy'
        · rw [h1, h2, hn] at hxy'
          exact absurd rfl hxy'
        · rw [h1, h2, hn] at hxy'
          exact absurd rfl hxy'
      · left
        have h1 := hsB.bd hx
        have h2 := hsB.2 y (by omega)
        omega
    · left
      have h1 := hsB.2 x (by omega)
      by_cases hy : -(m : ℤ) ≤ y ∧ y ≤ m
      · have h2 := hsB.bd hy
        omega
      · have h2 := hsB.2 y (by omega)
        omega
  obtain ⟨D, hD⟩ : ∃ D : ℤ × ℤ → ℤ, D = fun p =>
      (if p.1 < p.2 ∧ u (SS k (v p.2)) < u (SS k (v p.1)) ∧ par p.1 ≠ par p.2 then (1 : ℤ) else 0) -
      (if p.1 < p.2 ∧ u (v p.2) < u (v p.1) ∧ par p.1 ≠ par p.2 then (1 : ℤ) else 0) := ⟨_, rfl⟩
  have hS : ∀ x, x ∈ Finset.Icc (-(n : ℤ)) n ↔ s x ∈ Finset.Icc (-(n : ℤ)) n := by
    intro x
    rw [Finset.mem_Icc, Finset.mem_Icc]
    exact hsn.bd_iff x
  have h1 := sum_reindex s hS D
  have h2 : ∀ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, D (s p.1, s p.2) = -D p := by
    rintro ⟨x, y⟩ _
    rw [hD]
    simp only [hvs, hSS, hsp]
    by_cases hxy : par x = par y
    · simp only [hxy, ne_eq, not_true_eq_false, and_false, if_false, sub_zero, neg_zero]
    · rcases hord x y hxy with h | h
      · simp only [h]
        ring
      · simp only [h]
        ring
  rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib] at h1
  have h3 : ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, D p = 0 := by omega
  rw [hD, Finset.sum_sub_distrib] at h3
  have h4 : (LL n par (u * (SS k * v)) : ℤ) - LL n par (u * v) = 0 := by
    rw [LL_cast, LL_cast]
    exact h3
  omega

lemma LL_chess {n m : ℕ} (hmn : m ≤ n) {u v : Equiv.Perm ℤ} (hu : BZ n u)
    (hs : ∀ i : ℕ, i < m → u i < u (i + 1)) (hv : BZ m v) (hp : ∀ x, par (v x) = par x) :
    LL n par (u * v) = LL n par u + LL m par v := by
  rw [← LL_mono hmn par hv]
  have hS : ∀ x, x ∈ Finset.Icc (-(n : ℤ)) n ↔ v x ∈ Finset.Icc (-(n : ℤ)) n := by
    intro x
    rw [Finset.mem_Icc, Finset.mem_Icc]
    exact (hv.mono hmn).bd_iff x
  have h1 := LL_cast n par (u * v)
  have h2 := LL_cast n par u
  have h3 := LL_cast n par v
  rw [← sum_reindex v hS] at h2
  have h4 : (LL n par (u * v) : ℤ) = LL n par u + LL n par v := by
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨x, y⟩ _
    simp only [Equiv.Perm.mul_apply, hp]
    by_cases hxy : par x = par y
    · simp only [hxy, ne_eq, not_true_eq_false, and_false, if_false, add_zero]
    · simp only [ne_eq, hxy, not_false_eq_true, and_true]
      have hne : u (v x) ≠ u (v y) := fun hc => hxy (by
        rw [v.injective (u.injective hc)])
      by_cases hx : -(m : ℤ) ≤ x ∧ x ≤ m
      · by_cases hy : -(m : ℤ) ≤ y ∧ y ≤ m
        · simp only [mono_sym_iff hu hs (hv.bd hy) (hv.bd hx)]
          split_ifs <;> omega
        · have h5 := hv.bd hx
          have h6 := hv.2 y (by omega)
          split_ifs <;> omega
      · have h5 := hv.2 x (by omega)
        by_cases hy : -(m : ℤ) ≤ y ∧ y ≤ m
        · have h6 := hv.bd hy
          split_ifs <;> omega
        · have h6 := hv.2 y (by omega)
          simp only [h5, h6]
          split_ifs <;> omega
  omega

lemma chess_of_not_bad {m : ℕ} {v : Equiv.Perm ℤ} (hv : BZ m v)
    (hb : ¬ ∃ k : ℕ, k < m ∧ par (v⁻¹ (k : ℤ)) = par (v⁻¹ ((k : ℤ) + 1))) (x : ℤ) :
    par (v x) = par x := by
  have h1 : ∀ k : ℕ, k ≤ m → par (v⁻¹ (k : ℤ)) = par k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, hv.inv.zero]
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h3 : par (v⁻¹ (k : ℤ)) ≠ par (v⁻¹ ((k : ℤ) + 1)) := fun hc => hb ⟨k, by omega, hc⟩
      push_cast
      unfold par at h2 h3 ⊢
      omega
  have h2 : ∀ z, par (v⁻¹ z) = par z := by
    intro z
    by_cases hz : z < -(m : ℤ) ∨ (m : ℤ) < z
    · rw [hv.inv.2 z hz]
    · rcases le_total 0 z with h0 | h0
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        exact h1 k (by omega)
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (a := -z) (by omega)
        have h3 := h1 k (by omega)
        rw [← hk, hv.inv.1, par_neg, par_neg] at h3
        exact h3
  have h3 := h2 (v x)
  rw [perm_iaa] at h3
  exact h3.symm

open Classical in
/-- Elements of `BZ n` whose descents (positions `0, ..., n - 1`) lie in `J`. -/
noncomputable def VV (n : ℕ) (J : Finset ℕ) : Finset (Equiv.Perm ℤ) :=
  (FB n).filter fun σ => ∀ i : ℕ, i < n → σ (i + 1) < σ i → i ∈ J

lemma mem_VV {n : ℕ} {J : Finset ℕ} {σ : Equiv.Perm ℤ} :
    σ ∈ VV n J ↔ BZ n σ ∧ ∀ i : ℕ, i < n → σ (i + 1) < σ i → i ∈ J := by
  unfold VV
  rw [Finset.mem_filter, mem_FB]

/-- The signed generating polynomial. -/
noncomputable def AA (n : ℕ) (J : Finset ℕ) : Polynomial ℤ :=
  ∑ σ ∈ VV n J, chi n σ • (Polynomial.X : Polynomial ℤ) ^ (LL n par σ / 2)

/-- `k` is a bad value of `v`. -/
def Bad (m : ℕ) (v : Equiv.Perm ℤ) (k : ℕ) : Prop :=
  k < m ∧ par (v⁻¹ (k : ℤ)) = par (v⁻¹ ((k : ℤ) + 1))

open Classical in
/-- The sign reversing involution. -/
noncomputable def flp (P : ℕ → Prop) (v : Equiv.Perm ℤ) : Equiv.Perm ℤ :=
  if ∃ k, P k then SS (sInf {k | P k}) * v else v

lemma Bad_swap {m k : ℕ} {v : Equiv.Perm ℤ} (hv : BZ m v) (hk : Bad m v k) :
    Bad m (SS k * v) = Bad m v := by
  have h1 : ∀ z, par ((SS k * v)⁻¹ z) = par (v⁻¹ z) := by
    intro z
    rw [mul_inv_rev, SS_inv, Equiv.Perm.mul_apply]
    exact par_inv_sv hv hk.2 z
  funext j
  unfold Bad
  rw [h1, h1]

lemma VV_swap {m k : ℕ} {J : Finset ℕ} {v : Equiv.Perm ℤ} (hv : v ∈ VV m J) (hk : Bad m v k) :
    SS k * v ∈ VV m J := by
  rw [mem_VV] at hv ⊢
  obtain ⟨hB, hv⟩ := hv
  refine ⟨(BZ_SS hk.1).mul hB, fun i hi hd => ?_⟩
  apply hv i hi
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, SS_apply, SS_apply] at hd
  have hn : ∀ z, par (v⁻¹ (-z)) = par (v⁻¹ z) := fun z => by rw [hB.inv.1, par_neg]
  have hxy' : par (v⁻¹ (v ((i : ℤ) + 1))) ≠ par (v⁻¹ (v i)) := by
    rw [perm_iaa, perm_iaa]
    unfold par
    omega
  have hp := hk.2
  rcases sv_lt k (v ((i : ℤ) + 1)) (v i) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact h.mp hd
  · rw [h1, h2] at hxy'
    exact absurd hp hxy'
  · rw [h1, h2] at hxy'
    exact absurd hp.symm hxy'
  · rw [h1, h2, hn, hn] at hxy'
    exact absurd hp hxy'
  · rw [h1, h2, hn, hn] at hxy'
    exact absurd hp.symm hxy'
  · rw [h1, h2, hn] at hxy'
    exact absurd rfl hxy'
  · rw [h1, h2, hn] at hxy'
    exact absurd rfl hxy'

lemma sum_fixed {n m : ℕ} (hmn : m ≤ n) (J : Finset ℕ) {u : Equiv.Perm ℤ} (hu : BZ n u)
    (hs : ∀ i : ℕ, i < m → u i < u (i + 1)) :
    ∑ v ∈ VV m J, chi m v • (Polynomial.X : Polynomial ℤ) ^ (LL n par (u * v) / 2) =
    Polynomial.X ^ (LL n par u / 2) * AA m J := by
  unfold AA
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hflp : ∀ v ∈ VV m J, (∃ k, Bad m v k) →
      ∃ k, Bad m v k ∧ flp (Bad m v) v = SS k * v := by
    intro v _ h
    refine ⟨sInf {k | Bad m v k}, Nat.sInf_mem (s := {k | Bad m v k}) h, ?_⟩
    unfold flp
    rw [if_pos h]
  have hflp' : ∀ v, (¬ ∃ k, Bad m v k) → flp (Bad m v) v = v := by
    intro v h
    unfold flp
    rw [if_neg h]
  have hzero : ∀ v ∈ VV m J, (¬ ∃ k, Bad m v k) →
      chi m v • (Polynomial.X : Polynomial ℤ) ^ (LL n par (u * v) / 2) -
      Polynomial.X ^ (LL n par u / 2) * chi m v • Polynomial.X ^ (LL m par v / 2) = 0 := by
    intro v hv h
    have hB := (mem_VV.mp hv).1
    have h1 := LL_chess hmn hu hs hB (chess_of_not_bad hB h)
    obtain ⟨a, ha⟩ := LL_even par_neg hu
    obtain ⟨b, hb⟩ := LL_even par_neg hB
    have h2 : LL n par (u * v) / 2 = LL n par u / 2 + LL m par v / 2 := by omega
    rw [h2, mul_smul_comm, pow_add, sub_self]
  have hadd : ∀ v ∈ VV m J, (∃ k, Bad m v k) →
      (chi m v • (Polynomial.X : Polynomial ℤ) ^ (LL n par (u * v) / 2) -
      Polynomial.X ^ (LL n par u / 2) * chi m v • Polynomial.X ^ (LL m par v / 2)) +
      (chi m (flp (Bad m v) v) • (Polynomial.X : Polynomial ℤ) ^
        (LL n par (u * (flp (Bad m v) v)) / 2) -
      Polynomial.X ^ (LL n par u / 2) * chi m (flp (Bad m v) v) •
        Polynomial.X ^ (LL m par (flp (Bad m v) v) / 2)) = 0 := by
    intro v hv h
    have hB := (mem_VV.mp hv).1
    obtain ⟨k, hk, he⟩ := hflp v hv h
    rw [he, LL_swap hmn hk.1 hu hs hB hk.2, chi_mul (BZ_SS hk.1) hB, chi_SS hk.1]
    have h3 := LL_swap le_rfl hk.1 (BZ.one m) (fun i _ => by
      rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]; omega) hB hk.2
    rw [one_mul, one_mul] at h3
    rw [h3]
    simp only [neg_mul, one_mul, neg_smul, mul_neg]
    ring
  refine Finset.sum_involution (fun v _ => flp (Bad m v) v) ?_ ?_ ?_ ?_
  · intro v hv
    by_cases h : ∃ k, Bad m v k
    · exact hadd v hv h
    · simp only [hflp' v h]
      rw [hzero v hv h, add_zero]
  · intro v hv hne
    by_cases h : ∃ k, Bad m v k
    · obtain ⟨k, hk, he⟩ := hflp v hv h
      rw [he]
      intro hc
      have h1 : SS k = 1 := mul_eq_right.mp hc
      have h2 := chi_SS hk.1
      rw [h1, chi_one] at h2
      omega
    · exact absurd (hzero v hv h) hne
  · intro v hv
    by_cases h : ∃ k, Bad m v k
    · obtain ⟨k, hk, he⟩ := hflp v hv h
      rw [he]
      exact VV_swap hv hk
    · rw [hflp' v h]
      exact hv
  · intro v hv
    by_cases h : ∃ k, Bad m v k
    · have hk : Bad m v (sInf {k | Bad m v k}) := Nat.sInf_mem (s := {k | Bad m v k}) h
      have he : flp (Bad m v) v = SS (sInf {k | Bad m v k}) * v := by
        unfold flp
        rw [if_pos h]
      have hB := (mem_VV.mp hv).1
      have h4 : Bad m (flp (Bad m v) v) = Bad m v := by
        rw [he]
        exact Bad_swap hB hk
      show flp (Bad m (flp (Bad m v) v)) (flp (Bad m v) v) = v
      rw [h4]
      rw [he]
      unfold flp
      rw [if_pos h, ← mul_assoc, SS_SS, one_mul]
    · simp only [hflp' v h]

lemma exists_coset {n m : ℕ} (hmn : m ≤ n) {w : Equiv.Perm ℤ} (hw : BZ n w) :
    ∃ v, BZ m v ∧ ∀ i : ℕ, i < m → (w * v) i < (w * v) (i + 1) := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (FB m) (fun v => NN n (w * v))
    ⟨1, mem_FB.mpr (BZ.one m)⟩
  rw [mem_FB] at hv
  refine ⟨v, hv, fun i hi => ?_⟩
  by_contra hc
  have h1 := NN_gen (n := n) (i := i) (by omega) (hw.mul (hv.mono hmn))
  rw [if_neg hc, mul_assoc] at h1
  have h2 := hmin (v * SS i) (mem_FB.mpr (hv.mul (BZ_SS hi)))
  omega

theorem AA_fac {n m : ℕ} (hmn : m < n) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < m) :
    AA n (insert m J) = AA n {m} * AA m J := by
  have hstep : ∀ u ∈ VV n {m}, ∀ i : ℕ, i < n → i ≠ m → u i < u (i + 1) := by
    intro u hu i hi him
    by_contra hc
    have h1 := step_ne u i
    have h2 := (mem_VV.mp hu).2 i hi (by omega)
    exact him (Finset.mem_singleton.mp h2)
  have h1 : AA n {m} * AA m J = ∑ p ∈ VV n {m} ×ˢ VV m J,
      chi n (p.1 * p.2) • (Polynomial.X : Polynomial ℤ) ^ (LL n par (p.1 * p.2) / 2) := by
    rw [Finset.sum_product]
    conv_lhs => rw [show AA n {m} = ∑ σ ∈ VV n {m},
      chi n σ • (Polynomial.X : Polynomial ℤ) ^ (LL n par σ / 2) from rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hB := (mem_VV.mp hu).1
    rw [smul_mul_assoc, ← sum_fixed hmn.le J hB (fun i hi => hstep u hu i (by omega) (by omega)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hBv := (mem_VV.mp hv).1
    simp only
    rw [chi_mul hB (hBv.mono hmn.le), chi_mono hmn.le hBv, mul_smul]
  rw [h1]
  symm
  unfold AA
  refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨hu, hv⟩ := hp
    simp only at hu hv ⊢
    have hBu := (mem_VV.mp hu).1
    have hBv := (mem_VV.mp hv).1
    rw [mem_VV]
    refine ⟨hBu.mul (hBv.mono hmn.le), fun i hi hd => ?_⟩
    rw [Finset.mem_insert]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hd
    rcases lt_trichotomy i m with him | him | him
    · right
      apply (mem_VV.mp hv).2 i him
      rwa [mono_sym_iff hBu (fun i hi => hstep u hu i (by omega) (by omega))
        (hBv.bd (by omega)) (hBv.bd (by omega))] at hd
    · exact Or.inl him
    · exfalso
      rw [hBv.2 _ (by omega), hBv.2 _ (by omega)] at hd
      have := hstep u hu i hi (by omega)
      omega
  · rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' he
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    obtain ⟨hu, hv⟩ := hp
    obtain ⟨hu', hv'⟩ := hp'
    simp only at hu hv hu' hv' he
    have hBu := (mem_VV.mp hu).1
    have hBv := (mem_VV.mp hv).1
    have hBv' := (mem_VV.mp hv').1
    have ht : BZ m (v * v'⁻¹) := hBv.mul hBv'.inv
    have e1 : u' = u * (v * v'⁻¹) := by
      rw [← mul_assoc, he, mul_assoc, mul_inv_cancel, mul_one]
    have e2 : v * v'⁻¹ = 1 := by
      apply eq_one_of_steps ht
      intro i hi
      have h2 := hstep u' hu' i (by omega) (by omega)
      rw [e1, Equiv.Perm.mul_apply u, Equiv.Perm.mul_apply u,
        mono_sym_iff hBu (fun i hi => hstep u hu i (by omega) (by omega))
        (ht.bd (by omega)) (ht.bd (by omega))] at h2
      exact h2
    rw [e2, mul_one] at e1
    rw [e1, mul_inv_eq_one.mp e2]
  · intro w hw
    rw [Finset.mem_coe, mem_VV] at hw
    obtain ⟨hB, hw⟩ := hw
    obtain ⟨v, hv, hinc⟩ := exists_coset hmn.le hB
    have hBu : BZ n (w * v) := hB.mul (hv.mono hmn.le)
    refine ⟨(w * v, v⁻¹), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product]
      constructor
      · simp only
        rw [mem_VV]
        refine ⟨hBu, fun i hi hd => ?_⟩
        rw [Finset.mem_singleton]
        rcases lt_trichotomy i m with him | him | him
        · have := hinc i him
          omega
        · exact him
        · exfalso
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv.2 _ (by omega),
            hv.2 _ (by omega)] at hd
          have h2 := hw i hi hd
          rw [Finset.mem_insert] at h2
          rcases h2 with h2 | h2
          · omega
          · have := hJ i h2
            omega
      · simp only
        rw [mem_VV]
        refine ⟨hv.inv, fun i hi hd => ?_⟩
        rw [← mono_sym_iff hBu hinc (hv.inv.bd (by omega)) (hv.inv.bd (by omega)),
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, perm_aia, perm_aia] at hd
        have h2 := hw i (by omega) hd
        rw [Finset.mem_insert] at h2
        rcases h2 with h2 | h2
        · omega
        · exact h2
    · simp only
      rw [mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨u, v⟩ _
    rfl

lemma AA_empty (m : ℕ) : AA m ∅ = 1 := by
  have h : VV m ∅ = {1} := by
    ext σ
    rw [mem_VV, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      apply eq_one_of_steps h1
      intro i hi
      by_contra hc
      have h3 := step_ne σ i
      exact absurd (h2 i hi (by omega)) (Finset.notMem_empty i)
    · rintro rfl
      refine ⟨BZ.one m, fun i hi hd => ?_⟩
      rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply] at hd
      omega
  unfold AA
  rw [h, Finset.sum_singleton, chi_one, LL_one, Nat.zero_div, pow_zero, one_smul]

/-- Colouring: parity on `[-b, b]`, parity shifted by `e` outside. -/
def col (b e : ℕ) (x : ℤ) : ℤ := if -(b : ℤ) ≤ x ∧ x ≤ b then x % 2 else (x + e) % 2

lemma col_neg (b e : ℕ) (x : ℤ) : col b e (-x) = col b e x := by
  unfold col
  split_ifs <;> omega

/-- The map moving position `j` to `z` (`z = n` or `z = -n`) and closing the gap. -/
def cf (n j : ℕ) (z x : ℤ) : ℤ :=
  if x = j then z else if x = -j then -z else if (j : ℤ) < x ∧ x ≤ n then x - 1
  else if -(n : ℤ) ≤ x ∧ x < -j then x + 1 else x

/-- Inverse of `cf`. -/
def ci (n j : ℕ) (z x : ℤ) : ℤ :=
  if x = z then j else if x = -z then -j else if (j : ℤ) ≤ x ∧ x < n then x + 1
  else if -(n : ℤ) < x ∧ x ≤ -j then x - 1 else x

lemma cf_spec (n j : ℕ) (z x : ℤ) : (x = j ∧ cf n j z x = z) ∨
    (x ≠ j ∧ x = -j ∧ cf n j z x = -z) ∨
    (x ≠ j ∧ x ≠ -j ∧ (j : ℤ) < x ∧ x ≤ n ∧ cf n j z x = x - 1) ∨
    (x ≠ j ∧ x ≠ -j ∧ ¬((j : ℤ) < x ∧ x ≤ n) ∧ -(n : ℤ) ≤ x ∧ x < -j ∧ cf n j z x = x + 1) ∨
    (x ≠ j ∧ x ≠ -j ∧ ¬((j : ℤ) < x ∧ x ≤ n) ∧ ¬(-(n : ℤ) ≤ x ∧ x < -j) ∧ cf n j z x = x) := by
  unfold cf
  split_ifs <;> omega

lemma ci_spec (n j : ℕ) (z x : ℤ) : (x = z ∧ ci n j z x = j) ∨
    (x ≠ z ∧ x = -z ∧ ci n j z x = -j) ∨
    (x ≠ z ∧ x ≠ -z ∧ (j : ℤ) ≤ x ∧ x < n ∧ ci n j z x = x + 1) ∨
    (x ≠ z ∧ x ≠ -z ∧ ¬((j : ℤ) ≤ x ∧ x < n) ∧ -(n : ℤ) < x ∧ x ≤ -j ∧ ci n j z x = x - 1) ∨
    (x ≠ z ∧ x ≠ -z ∧ ¬((j : ℤ) ≤ x ∧ x < n) ∧ ¬(-(n : ℤ) < x ∧ x ≤ -j) ∧ ci n j z x = x) := by
  unfold ci
  split_ifs <;> omega

/-- `cf` as a permutation. -/
def cyc (n j : ℕ) (z : ℤ) (hj : 1 ≤ j ∧ j ≤ n) (hz : z = n ∨ z = -n) : Equiv.Perm ℤ where
  toFun := cf n j z
  invFun := ci n j z
  left_inv x := by
    have h1 := cf_spec n j z x
    have h2 := ci_spec n j z (cf n j z x)
    omega
  right_inv x := by
    have h1 := ci_spec n j z x
    have h2 := cf_spec n j z (ci n j z x)
    omega

lemma cyc_apply {n j : ℕ} {z : ℤ} (hj : 1 ≤ j ∧ j ≤ n) (hz : z = n ∨ z = -n) (x : ℤ) :
    cyc n j z hj hz x = cf n j z x := rfl

lemma cyc_BZ {n j : ℕ} {z : ℤ} (hj : 1 ≤ j ∧ j ≤ n) (hz : z = n ∨ z = -n) :
    BZ n (cyc n j z hj hz) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [cyc_apply, cyc_apply]
    have h1 := cf_spec n j z x
    have h2 := cf_spec n j z (-x)
    omega
  · rw [cyc_apply]
    have h1 := cf_spec n j z x
    omega

lemma sv_spec (i : ℕ) (hi : i ≠ 0) (x : ℤ) : (x = i ∧ sv i x = i + 1) ∨ (x = i + 1 ∧ sv i x = i) ∨
    (x = -i ∧ sv i x = -(i + 1)) ∨ (x = -(i + 1) ∧ sv i x = -i) ∨
    (x ≠ i ∧ x ≠ i + 1 ∧ x ≠ -i ∧ x ≠ -(i + 1) ∧ sv i x = x) := by
  unfold sv
  simp only [if_neg hi]
  split_ifs <;> omega

lemma cyc_step {n j : ℕ} {z : ℤ} (hj : 1 ≤ j ∧ j ≤ n) (hj' : 1 ≤ j + 1 ∧ j + 1 ≤ n)
    (hz : z = n ∨ z = -n) : cyc n j z hj hz = cyc n (j + 1) z hj' hz * SS j := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply, cyc_apply, cyc_apply, SS_apply]
  have h1 := cf_spec n j z x
  have h2 := sv_spec j (by omega) x
  have h3 := cf_spec n (j + 1) z (sv j x)
  push_cast at h3
  omega

lemma chi_cyc {n : ℕ} {z : ℤ} (hz : z = n ∨ z = -n) (hn : 1 ≤ n ∧ n ≤ n) :
    ∀ (d j : ℕ) (hj : 1 ≤ j ∧ j ≤ n), j + d = n →
      chi n (cyc n j z hj hz) = (-1) ^ d * chi n (cyc n n z hn hz) := by
  intro d
  induction d with
  | zero =>
    intro j hj hd
    have : j = n := by omega
    subst this
    rw [pow_zero, one_mul]
  | succ d ih =>
    intro j hj hd
    rw [cyc_step hj (by omega) hz, chi_gen (by omega) (cyc_BZ _ _), ih (j + 1) (by omega) (by omega),
      pow_succ]
    ring

lemma cyc_top {n : ℕ} (hn : 1 ≤ n ∧ n ≤ n) : cyc n n (n : ℤ) hn (Or.inl rfl) = 1 := by
  apply Equiv.ext
  intro x
  rw [cyc_apply, Equiv.Perm.one_apply]
  have h1 := cf_spec n n n x
  omega

lemma chi_flip (n : ℕ) : ∀ (j : ℕ) (hj : 1 ≤ j + 1 ∧ j + 1 ≤ j + 1), j + 1 ≤ n →
    chi n (cyc (j + 1) (j + 1) (-((j + 1 : ℕ) : ℤ)) hj (Or.inr rfl)) = -1 := by
  intro j
  induction j with
  | zero =>
    intro hj hn
    have : cyc (0 + 1) (0 + 1) (-((0 + 1 : ℕ) : ℤ)) hj (Or.inr rfl) = SS 0 := by
      apply Equiv.ext
      intro x
      rw [cyc_apply, SS_apply]
      have h1 := cf_spec (0 + 1) (0 + 1) (-((0 + 1 : ℕ) : ℤ)) x
      unfold sv
      push_cast at h1 ⊢
      split_ifs <;> omega
    rw [this, chi_SS hn]
  | succ j ih =>
    intro hj hn
    have h : cyc (j + 1 + 1) (j + 1 + 1) (-((j + 1 + 1 : ℕ) : ℤ)) hj (Or.inr rfl) =
        SS (j + 1) * cyc (j + 1) (j + 1) (-((j + 1 : ℕ) : ℤ)) (by omega) (Or.inr rfl) *
          SS (j + 1) := by
      apply Equiv.ext
      intro x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, cyc_apply, cyc_apply, SS_apply, SS_apply]
      have h1 := cf_spec (j + 1 + 1) (j + 1 + 1) (-((j + 1 + 1 : ℕ) : ℤ)) x
      have h2 := sv_spec (j + 1) (by omega) x
      have h3 := cf_spec (j + 1) (j + 1) (-((j + 1 : ℕ) : ℤ)) (sv (j + 1) x)
      have h4 := sv_spec (j + 1) (by omega) (cf (j + 1) (j + 1) (-((j + 1 : ℕ) : ℤ)) (sv (j + 1) x))
      generalize cf (j + 1 + 1) (j + 1 + 1) (-((j + 1 + 1 : ℕ) : ℤ)) x = A at *
      generalize sv (j + 1) x = B at *
      generalize cf (j + 1) (j + 1) (-((j + 1 : ℕ) : ℤ)) B = C at *
      generalize sv (j + 1) C = D at *
      push_cast at h1 h2 h3 h4
      omega
    have hB : BZ n (cyc (j + 1) (j + 1) (-((j + 1 : ℕ) : ℤ)) (by omega) (Or.inr rfl)) :=
      (cyc_BZ _ _).mono (by omega)
    have hS : BZ n (SS (j + 1)) := BZ_SS (by omega)
    rw [h, chi_gen (by omega) (hS.mul hB), chi_mul hS hB, ih _ (by omega), chi_SS (by omega)]
    norm_num

lemma chi_cyc_pos {n j : ℕ} (hj : 1 ≤ j ∧ j ≤ n) :
    chi n (cyc n j (n : ℤ) hj (Or.inl rfl)) = (-1) ^ (n - j) := by
  rw [chi_cyc (Or.inl rfl) (by omega) (n - j) j hj (by omega), cyc_top, chi_one, mul_one]

lemma chi_cyc_neg {n j : ℕ} (hj : 1 ≤ j ∧ j ≤ n) :
    chi n (cyc n j (-(n : ℤ)) hj (Or.inr rfl)) = -(-1) ^ (n - j) := by
  rw [chi_cyc (Or.inr rfl) (by omega) (n - j) j hj (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [chi_flip (m + 1) m (by omega) le_rfl]
  ring

/-- Weight of the removed maximal value at position `p`. -/
noncomputable def KK (n : ℕ) (C : ℤ → ℤ) (p : ℤ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n).filter fun y => p < y ∧ C p ≠ C y).card

lemma LL_rem {k j : ℕ} {z p : ℤ} (hj : 1 ≤ j ∧ j ≤ k + 1)
    (hz : z = ((k + 1 : ℕ) : ℤ) ∨ z = -((k + 1 : ℕ) : ℤ))
    (hp : (p = j ∧ z = ((k + 1 : ℕ) : ℤ)) ∨ (p = -j ∧ z = -((k + 1 : ℕ) : ℤ)))
    {C C' : ℤ → ℤ} (hC : ∀ x, C (-x) = C x)
    (hCC : ∀ x, -((k + 1 : ℕ) : ℤ) ≤ x → x ≤ ((k + 1 : ℕ) : ℤ) → x ≠ j → x ≠ -j →
      C' (cf (k + 1) j z x) = C x)
    {w : Equiv.Perm ℤ} (hw : BZ k w) :
    LL (k + 1) C (w * cyc (k + 1) j z hj hz) = LL k C' w + 2 * KK (k + 1) C p := by
  rw [← LL_mono (n := k + 1) (Nat.le_succ k) C' hw]
  have hcB := cyc_BZ hj hz
  have hS : ∀ x, x ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) ↔
      cyc (k + 1) j z hj hz x ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
    intro x
    rw [Finset.mem_Icc, Finset.mem_Icc]
    exact hcB.bd_iff x
  have h1 := LL_cast (k + 1) C (w * cyc (k + 1) j z hj hz)
  have h2 := LL_cast (k + 1) C' w
  rw [← sum_reindex (cyc (k + 1) j z hj hz) hS] at h2
  have hKa : (KK (k + 1) C p : ℤ) = ∑ y ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
      (if p < y ∧ C p ≠ C y then (1 : ℤ) else 0) := by
    unfold KK
    rw [Finset.sum_boole]
  have hKb : (KK (k + 1) C p : ℤ) = ∑ x ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
      (if x < -p ∧ C p ≠ C x then (1 : ℤ) else 0) := by
    rw [hKa]
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _
      exact neg_neg x
    · intro x _
      exact neg_neg x
    · intro x _
      have : p < x ↔ -x < -p := by omega
      simp only [hC, this]
  have hpm : p ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  have hpm' : -p ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]
    omega
  have hKa' : (KK (k + 1) C p : ℤ) = ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
      (if q.1 = p then (if p < q.2 ∧ C p ≠ C q.2 then (1 : ℤ) else 0) else 0) := by
    rw [Finset.sum_product_right, hKa]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq', if_pos hpm]
  have hKb' : (KK (k + 1) C p : ℤ) = ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
      (if q.2 = -p then (if q.1 < -p ∧ C p ≠ C q.1 then (1 : ℤ) else 0) else 0) := by
    rw [Finset.sum_product, hKb]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq', if_pos hpm']
  have h3 : (LL (k + 1) C (w * cyc (k + 1) j z hj hz) : ℤ) =
      LL (k + 1) C' w + KK (k + 1) C p + KK (k + 1) C p := by
    nth_rewrite 1 [hKa']
    rw [hKb', h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨x, y⟩ hq
    simp only [Finset.mem_product, Finset.mem_Icc] at hq
    simp only [Equiv.Perm.mul_apply, cyc_apply]
    have hwn : w ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := hw.2 _ (by omega)
    have hwn' : w (-((k + 1 : ℕ) : ℤ)) = -((k + 1 : ℕ) : ℤ) := hw.2 _ (by omega)
    have hcp : cf (k + 1) j z p = ((k + 1 : ℕ) : ℤ) := by
      have := cf_spec (k + 1) j z p
      omega
    have hcp' : cf (k + 1) j z (-p) = -((k + 1 : ℕ) : ℤ) := by
      have := cf_spec (k + 1) j z (-p)
      omega
    have hin : ∀ x, -((k + 1 : ℕ) : ℤ) ≤ x → x ≤ ((k + 1 : ℕ) : ℤ) → x ≠ p → x ≠ -p →
        (-(k : ℤ) ≤ cf (k + 1) j z x ∧ cf (k + 1) j z x ≤ k) ∧ C' (cf (k + 1) j z x) = C x := by
      intro x hx1 hx2 hx3 hx4
      refine ⟨?_, hCC x hx1 hx2 (by omega) (by omega)⟩
      have := cf_spec (k + 1) j z x
      omega
    have hCp := hC p
    by_cases hx1 : x = p
    · subst hx1
      by_cases hy1 : y = x
      · subst hy1
        split_ifs <;> omega
      · by_cases hy2 : y = -x
        · subst hy2
          simp only [hcp, hcp', hwn, hwn', hCp]
          split_ifs <;> omega
        · obtain ⟨h4, h5⟩ := hin y hq.2.1 hq.2.2 hy1 hy2
          have h6 := hw.bd h4
          simp only [hcp, hwn, h5]
          split_ifs <;> omega
    · by_cases hx2 : x = -p
      · subst hx2
        by_cases hy1 : y = p
        · subst hy1
          simp only [hcp, hcp', hwn, hwn', hCp]
          split_ifs <;> omega
        · by_cases hy2 : y = -p
          · subst hy2
            split_ifs <;> omega
          · obtain ⟨h4, h5⟩ := hin y hq.2.1 hq.2.2 hy1 hy2
            have h6 := hw.bd h4
            simp only [hcp', hwn', h5]
            split_ifs <;> omega
      · obtain ⟨h7, h8⟩ := hin x hq.1.1 hq.1.2 hx1 hx2
        have h9 := hw.bd h7
        by_cases hy1 : y = p
        · subst hy1
          simp only [hcp, hwn, h8]
          split_ifs <;> omega
        · by_cases hy2 : y = -p
          · subst hy2
            simp only [hcp', hwn', h8, hCp]
            split_ifs <;> omega
          · obtain ⟨h4, h5⟩ := hin y hq.2.1 hq.2.2 hy1 hy2
            have h10 : cf (k + 1) j z x < cf (k + 1) j z y ↔ x < y := by
              have e1 := cf_spec (k + 1) j z x
              have e2 := cf_spec (k + 1) j z y
              omega
            simp only [h8, h5, h10, if_neg hx1, if_neg hy2, add_zero]
            exact if_congr Iff.rfl rfl rfl
  omega

open Classical in
/-- Elements of `BZ n` increasing on `0, ..., b` and on `b + 1, ..., n`. -/
noncomputable def UU (n b : ℕ) : Finset (Equiv.Perm ℤ) :=
  (FB n).filter fun σ => ∀ i : ℕ, i < n → i ≠ b → σ i < σ (i + 1)

lemma mem_UU {n b : ℕ} {σ : Equiv.Perm ℤ} :
    σ ∈ UU n b ↔ BZ n σ ∧ ∀ i : ℕ, i < n → i ≠ b → σ i < σ (i + 1) := by
  unfold UU
  rw [Finset.mem_filter, mem_FB]

/-- The coloured one-block sums. -/
noncomputable def GG (n b e : ℕ) : Polynomial ℤ :=
  ∑ σ ∈ UU n b, chi n σ • (Polynomial.X : Polynomial ℤ) ^ (LL n (col b e) σ / 2)

lemma sum_rem {k j b b' e e' : ℕ} {z p : ℤ} (hj : 1 ≤ j ∧ j ≤ k + 1)
    (hz : z = ((k + 1 : ℕ) : ℤ) ∨ z = -((k + 1 : ℕ) : ℤ))
    (hp : (p = j ∧ z = ((k + 1 : ℕ) : ℤ)) ∨ (p = -j ∧ z = -((k + 1 : ℕ) : ℤ)))
    (hCC : ∀ x, -((k + 1 : ℕ) : ℤ) ≤ x → x ≤ ((k + 1 : ℕ) : ℤ) → x ≠ j → x ≠ -j →
      col b' e' (cf (k + 1) j z x) = col b e x)
    (hU : ∀ w, BZ k w → ((∀ i : ℕ, i < k + 1 → i ≠ b →
        w (cf (k + 1) j z i) < w (cf (k + 1) j z (i + 1))) ↔
      ∀ i : ℕ, i < k → i ≠ b' → w i < w (i + 1))) :
    ∑ σ ∈ (UU (k + 1) b).filter (fun σ => σ p = ((k + 1 : ℕ) : ℤ)),
      chi (k + 1) σ • (Polynomial.X : Polynomial ℤ) ^ (LL (k + 1) (col b e) σ / 2) =
    chi (k + 1) (cyc (k + 1) j z hj hz) •
      (Polynomial.X ^ KK (k + 1) (col b e) p * GG k b' e') := by
  have hcB := cyc_BZ hj hz
  have hcp : cyc (k + 1) j z hj hz p = ((k + 1 : ℕ) : ℤ) := by
    rw [cyc_apply]
    have := cf_spec (k + 1) j z p
    omega
  unfold GG
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (fun σ => σ * (cyc (k + 1) j z hj hz)⁻¹)
    (fun w => w * cyc (k + 1) j z hj hz) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter, mem_UU] at hσ
    obtain ⟨⟨hB, hI⟩, hσp⟩ := hσ
    have hB1 : BZ (k + 1) (σ * (cyc (k + 1) j z hj hz)⁻¹) := hB.mul hcB.inv
    have e1 : (σ * (cyc (k + 1) j z hj hz)⁻¹) ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by
      rw [Equiv.Perm.mul_apply, ← hcp, perm_iaa, hσp, hcp]
    have hB2 : BZ k (σ * (cyc (k + 1) j z hj hz)⁻¹) := by
      refine ⟨hB1.1, fun x hx => ?_⟩
      by_cases h1 : x = ((k + 1 : ℕ) : ℤ)
      · rw [h1, e1]
      · by_cases h2 : x = -((k + 1 : ℕ) : ℤ)
        · rw [h2, hB1.1, e1]
        · exact hB1.2 x (by omega)
    rw [mem_UU]
    refine ⟨hB2, (hU _ hB2).mp fun i hi hib => ?_⟩
    rw [← cyc_apply hj hz, ← cyc_apply hj hz, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      perm_iaa, perm_iaa]
    exact hI i hi hib
  · intro w hw
    rw [mem_UU] at hw
    rw [Finset.mem_filter, mem_UU]
    refine ⟨⟨(hw.1.mono (Nat.le_succ k)).mul hcB, (hU w hw.1).mpr hw.2⟩, ?_⟩
    rw [Equiv.Perm.mul_apply, hcp]
    exact hw.1.2 _ (by omega)
  · intro σ _
    rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro σ _
    rw [mul_assoc, mul_inv_cancel, mul_one]
  · intro σ hσ
    rw [Finset.mem_filter, mem_UU] at hσ
    obtain ⟨⟨hB, hI⟩, hσp⟩ := hσ
    obtain ⟨w, hw⟩ : ∃ w, w = σ * (cyc (k + 1) j z hj hz)⁻¹ := ⟨_, rfl⟩
    have hσw : σ = w * cyc (k + 1) j z hj hz := by
      rw [hw, mul_assoc, inv_mul_cancel, mul_one]
    have hB1 : BZ (k + 1) w := by
      rw [hw]
      exact hB.mul hcB.inv
    have e1 : w ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by
      rw [hw, Equiv.Perm.mul_apply, ← hcp, perm_iaa, hσp, hcp]
    have hB2 : BZ k w := by
      refine ⟨hB1.1, fun x hx => ?_⟩
      by_cases h1 : x = ((k + 1 : ℕ) : ℤ)
      · rw [h1, e1]
      · by_cases h2 : x = -((k + 1 : ℕ) : ℤ)
        · rw [h2, hB1.1, e1]
        · exact hB1.2 x (by omega)
    rw [← hw, hσw, LL_rem hj hz hp (col_neg b e) hCC hB2, chi_mul hB1 hcB,
      chi_mono (Nat.le_succ k) hB2]
    have h5 : (LL k (col b' e') w + 2 * KK (k + 1) (col b e) p) / 2 =
        KK (k + 1) (col b e) p + LL k (col b' e') w / 2 := by omega
    rw [h5, pow_add, mul_smul_comm, smul_smul, mul_comm (chi k w)]

lemma cnt (u r : ℤ) (l : ℕ) : ((Finset.Ioc u (u + l)).filter fun y => y % 2 ≠ r % 2).card =
    if (u + 1) % 2 = r % 2 then l / 2 else (l + 1) / 2 := by
  induction l with
  | zero =>
    rw [Nat.cast_zero, add_zero, Finset.Ioc_self, Finset.filter_empty, Finset.card_empty]
    split_ifs <;> rfl
  | succ l ih =>
    have h1 : Finset.Ioc u (u + ((l + 1 : ℕ) : ℤ)) = insert (u + l + 1) (Finset.Ioc u (u + l)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      push_cast
      omega
    have h2 : (u + l + 1) ∉ (Finset.Ioc u (u + l)).filter fun y => y % 2 ≠ r % 2 := by
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [h1, Finset.filter_insert]
    split_ifs at ih ⊢
    all_goals first
      | (rw [Finset.card_insert_of_notMem h2, ih]; omega)
      | (rw [ih]; omega)

lemma KK_a {n b e : ℕ} (hb : b ≤ n) (he : e ≤ 1) :
    KK n (col b e) b = (n - b + 1 - e) / 2 := by
  have h := cnt b (b + e) (n - b)
  have h1 : ((Finset.Icc (-(n : ℤ)) n).filter fun y => (b : ℤ) < y ∧ col b e b ≠ col b e y) =
      (Finset.Ioc (b : ℤ) (b + (n - b : ℕ))).filter fun y => y % 2 ≠ ((b : ℤ) + e) % 2 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    unfold col
    split_ifs <;> omega
  unfold KK
  rw [h1, h]
  split_ifs <;> omega

lemma KK_b {n b e : ℕ} : KK n (col b e) n = 0 := by
  unfold KK
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy
  rw [Finset.mem_Icc] at hy
  omega

lemma KK_c {n b e : ℕ} (hb : b < n) (he : e ≤ 1) :
    KK n (col b e) (-((b + 1 : ℕ) : ℤ)) = b + 1 - e + (n - b) / 2 := by
  have h1 := cnt (-((b + 1 : ℕ) : ℤ)) ((b : ℤ) + 1 + e) (2 * b + 1)
  have h2 := cnt b ((b : ℤ) + 1) (n - b)
  have h3 : ((Finset.Icc (-(n : ℤ)) n).filter fun y =>
      -((b + 1 : ℕ) : ℤ) < y ∧ col b e (-((b + 1 : ℕ) : ℤ)) ≠ col b e y) =
      ((Finset.Ioc (-((b + 1 : ℕ) : ℤ)) (-((b + 1 : ℕ) : ℤ) + (2 * b + 1 : ℕ))).filter
        fun y => y % 2 ≠ ((b : ℤ) + 1 + e) % 2) ∪
      ((Finset.Ioc (b : ℤ) (b + (n - b : ℕ))).filter fun y => y % 2 ≠ ((b : ℤ) + 1) % 2) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    unfold col
    split_ifs <;> omega
  unfold KK
  rw [h3, Finset.card_union_of_disjoint, h1, h2]
  · split_ifs <;> omega
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hy hy'
    omega

lemma part_a {k b e : ℕ} (hb : b + 1 ≤ k) (he : e ≤ 1) :
    ∑ σ ∈ (UU (k + 1) (b + 1)).filter (fun σ => σ ((b + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ)),
      chi (k + 1) σ • (Polynomial.X : Polynomial ℤ) ^ (LL (k + 1) (col (b + 1) e) σ / 2) =
    (-1 : ℤ) ^ (k - b) • (Polynomial.X ^ ((k - b + 1 - e) / 2) * GG k b (1 - e)) := by
  have hj : 1 ≤ b + 1 ∧ b + 1 ≤ k + 1 := by omega
  rw [sum_rem (b' := b) (e' := 1 - e) hj (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩), chi_cyc_pos,
    KK_a (by omega) he, show k + 1 - (b + 1) = k - b by omega]
  · intro x h1 h2 h3 h4
    have h5 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) x
    generalize cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) x = c at h5 ⊢
    unfold col
    split_ifs <;> omega
  · intro w hw
    have hn := hw.2 ((k + 1 : ℕ) : ℤ) (by omega)
    constructor
    · intro h i hi hib
      by_cases hib' : i < b
      · have h1 := h i (by omega) (by omega)
        have h2 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) i
        have h3 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (i + 1)
        have h4 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) i = i := by omega
        have h5 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (i + 1) = i + 1 := by omega
        rwa [h4, h5] at h1
      · have h1 := h (i + 1) (by omega) (by omega)
        have h2 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ)
        have h3 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (((i + 1 : ℕ) : ℤ) + 1)
        have h4 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) = i := by omega
        have h5 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (((i + 1 : ℕ) : ℤ) + 1) = i + 1 := by omega
        rwa [h4, h5] at h1
    · intro h i hi hib
      have h2 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) i
      have h3 := cf_spec (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (i + 1)
      rcases lt_trichotomy i b with hib' | hib' | hib'
      · have h4 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) i = i := by omega
        have h5 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (i + 1) = i + 1 := by omega
        rw [h4, h5]
        exact h i (by omega) (by omega)
      · have h4 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) i = i := by omega
        have h5 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (i + 1) = ((k + 1 : ℕ) : ℤ) := by omega
        rw [h4, h5, hn]
        have := hw.bd (x := i) (by omega)
        omega
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have h4 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) ((i' + 1 : ℕ) : ℤ) = i' := by omega
        have h5 : cf (k + 1) (b + 1) ((k + 1 : ℕ) : ℤ) (((i' + 1 : ℕ) : ℤ) + 1) = i' + 1 := by omega
        rw [h4, h5]
        exact h i' (by omega) (by omega)

lemma part_b {k b e : ℕ} (hb : b ≤ k) :
    ∑ σ ∈ (UU (k + 1) b).filter (fun σ => σ ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ)),
      chi (k + 1) σ • (Polynomial.X : Polynomial ℤ) ^ (LL (k + 1) (col b e) σ / 2) =
    GG k b e := by
  have hj : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
  have hid : ∀ x, cf (k + 1) (k + 1) ((k + 1 : ℕ) : ℤ) x = x := by
    intro x
    have := cf_spec (k + 1) (k + 1) ((k + 1 : ℕ) : ℤ) x
    omega
  rw [sum_rem (b' := b) (e' := e) hj (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩), chi_cyc_pos,
    KK_b, Nat.sub_self, pow_zero, pow_zero, one_mul, one_smul]
  · intro x _ _ _ _
    rw [hid]
  · intro w hw
    simp only [hid]
    have hn := hw.2 ((k + 1 : ℕ) : ℤ) (by omega)
    constructor
    · intro h i hi hib
      exact h i (by omega) hib
    · intro h i hi hib
      by_cases hik : i < k
      · exact h i hik hib
      · have h1 : i = k := by omega
        subst h1
        push_cast at hn
        rw [hn]
        have := hw.bd (x := i) (by omega)
        omega

lemma part_c {k b e : ℕ} (hb : b ≤ k) (he : e ≤ 1) :
    ∑ σ ∈ (UU (k + 1) b).filter (fun σ => σ (-((b + 1 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ)),
      chi (k + 1) σ • (Polynomial.X : Polynomial ℤ) ^ (LL (k + 1) (col b e) σ / 2) =
    (-1 : ℤ) ^ (k + 1 - b) •
      (Polynomial.X ^ (b + 1 - e + (k + 1 - b) / 2) * GG k b (1 - e)) := by
  have hj : 1 ≤ b + 1 ∧ b + 1 ≤ k + 1 := by omega
  rw [sum_rem (b' := b) (e' := 1 - e) hj (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩), chi_cyc_neg,
    KK_c (by omega) he, show k + 1 - b = k + 1 - (b + 1) + 1 by omega, pow_succ, mul_neg_one]
  · intro x h1 h2 h3 h4
    have h5 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) x
    generalize cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) x = c at h5 ⊢
    unfold col
    split_ifs <;> omega
  · intro w hw
    have hn := hw.2 (-((k + 1 : ℕ) : ℤ)) (by omega)
    constructor
    · intro h i hi hib
      by_cases hib' : i < b
      · have h1 := h i (by omega) (by omega)
        have h2 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) i
        have h3 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (i + 1)
        have h4 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) i = i := by omega
        have h5 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (i + 1) = i + 1 := by omega
        rwa [h4, h5] at h1
      · have h1 := h (i + 1) (by omega) (by omega)
        have h2 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) ((i + 1 : ℕ) : ℤ)
        have h3 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (((i + 1 : ℕ) : ℤ) + 1)
        have h4 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) ((i + 1 : ℕ) : ℤ) = i := by omega
        have h5 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (((i + 1 : ℕ) : ℤ) + 1) = i + 1 := by omega
        rwa [h4, h5] at h1
    · intro h i hi hib
      have h2 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) i
      have h3 := cf_spec (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (i + 1)
      by_cases hib' : i < b
      · have h4 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) i = i := by omega
        have h5 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (i + 1) = i + 1 := by omega
        rw [h4, h5]
        exact h i (by omega) (by omega)
      · by_cases hib2 : i = b + 1
        · have h4 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) i = -((k + 1 : ℕ) : ℤ) := by omega
          have h5 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (i + 1) = i := by omega
          rw [h4, h5, hn]
          have := hw.bd (x := i) (by omega)
          omega
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          have h4 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) ((i' + 1 : ℕ) : ℤ) = i' := by omega
          have h5 : cf (k + 1) (b + 1) (-((k + 1 : ℕ) : ℤ)) (((i' + 1 : ℕ) : ℤ) + 1) = i' + 1 := by
            omega
          rw [h4, h5]
          exact h i' (by omega) (by omega)

lemma pos_max {k b : ℕ} (hb : b ≤ k) {σ : Equiv.Perm ℤ} (hσ : σ ∈ UU (k + 1) b) :
    σ b = ((k + 1 : ℕ) : ℤ) ∨ σ ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) ∨
      σ (-((b + 1 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) := by
  obtain ⟨hB, hI⟩ := mem_UU.mp hσ
  obtain ⟨p, hp⟩ : ∃ p, σ p = ((k + 1 : ℕ) : ℤ) := ⟨σ⁻¹ _, perm_aia σ _⟩
  have h0 := hB.zero
  have hr := (hB.bd_iff p).mpr (by omega)
  rcases le_total 0 p with h | h
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h
    by_cases h1 : q = b
    · left
      rw [← h1]
      exact hp
    · by_cases h2 : q = k + 1
      · right; left
        rw [← h2]
        rw [← h2] at hp
        exact hp
      · exfalso
        have h3 := hI q (by omega) h1
        have h4 := hB.bd (x := (q : ℤ) + 1) (by omega)
        omega
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (a := -p) (by omega)
    have hq0 : q ≠ 0 := by
      rintro rfl
      have : p = 0 := by omega
      rw [this, h0] at hp
      omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hp' : σ ((q' : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by
      have h5 := hB.1 p
      have h6 : -p = (q' : ℤ) + 1 := by omega
      rw [h6, hp] at h5
      exact h5
    by_cases h1 : q' = b
    · right; right
      have h6 : p = -((b + 1 : ℕ) : ℤ) := by omega
      rw [← h6]
      exact hp
    · exfalso
      have h3 := hI q' (by omega) h1
      have h4 := hB.bd (x := (q' : ℤ)) (by omega)
      omega

lemma GG_split {k b e : ℕ} (hb : b ≤ k) (he : e ≤ 1) :
    GG (k + 1) b e = ∑ σ ∈ (UU (k + 1) b).filter (fun σ => σ b = ((k + 1 : ℕ) : ℤ)),
      chi (k + 1) σ • (Polynomial.X : Polynomial ℤ) ^ (LL (k + 1) (col b e) σ / 2) +
    GG k b e + (-1 : ℤ) ^ (k + 1 - b) •
      (Polynomial.X ^ (b + 1 - e + (k + 1 - b) / 2) * GG k b (1 - e)) := by
  rw [← part_c hb he, ← part_b (k := k) (b := b) (e := e) hb, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold GG
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hne : ∀ x y : ℤ, σ x = ((k + 1 : ℕ) : ℤ) → σ y = ((k + 1 : ℕ) : ℤ) → x = y :=
    fun x y hx hy => σ.injective (hx.trans hy.symm)
  rcases pos_max hb hσ with h | h | h
  · rw [if_pos h, if_neg, if_neg, add_zero, add_zero]
    · intro h'
      have := hne _ _ h h'
      omega
    · intro h'
      have := hne _ _ h h'
      omega
  · rw [if_pos h, if_neg, if_neg, add_zero, zero_add]
    · intro h'
      have := hne _ _ h h'
      omega
    · intro h'
      have := hne _ _ h h'
      omega
  · rw [if_pos h, if_neg, if_neg, add_zero, zero_add]
    · intro h'
      have := hne _ _ h h'
      omega
    · intro h'
      have := hne _ _ h h'
      omega

lemma GG_rec_zero {k e : ℕ} (he : e ≤ 1) :
    GG (k + 1) 0 e = GG k 0 e + (-1 : ℤ) ^ (k + 1) •
      (Polynomial.X ^ (1 - e + (k + 1) / 2) * GG k 0 (1 - e)) := by
  rw [GG_split (Nat.zero_le k) he, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty, zero_add,
    Nat.sub_zero, zero_add]
  intro σ hσ h
  rw [Nat.cast_zero, (mem_UU.mp hσ).1.zero] at h
  omega

lemma GG_rec_succ {k b e : ℕ} (hb : b + 1 ≤ k) (he : e ≤ 1) :
    GG (k + 1) (b + 1) e =
      (-1 : ℤ) ^ (k - b) • (Polynomial.X ^ ((k - b + 1 - e) / 2) * GG k b (1 - e)) +
      GG k (b + 1) e + (-1 : ℤ) ^ (k - b) •
      (Polynomial.X ^ (b + 1 + 1 - e + (k - b) / 2) * GG k (b + 1) (1 - e)) := by
  rw [GG_split hb he, part_a hb he, show k + 1 - (b + 1) = k - b by omega]

lemma GG_top (n e : ℕ) : GG n n e = 1 := by
  have h : UU n n = {1} := by
    ext σ
    rw [mem_UU, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact eq_one_of_steps h1 fun i hi => h2 i hi (by omega)
    · rintro rfl
      refine ⟨BZ.one n, fun i _ _ => ?_⟩
      rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      omega
  unfold GG
  rw [h, Finset.sum_singleton, chi_one, LL_one, Nat.zero_div, pow_zero, one_smul]

/-- The `t^2`-factorial. -/
noncomputable def QQ (j : ℕ) : Polynomial ℤ := ∏ s ∈ Finset.Icc 1 j, uline (2 * s)

lemma uline_succ (a : ℕ) : uline (a + 1) = 1 - Polynomial.X ^ (a + 1) := by
  unfold uline
  rw [if_neg (Nat.succ_ne_zero a)]

lemma ufact_succ (a : ℕ) : ufact (a + 1) = ufact a * (1 - Polynomial.X ^ (a + 1)) := by
  unfold ufact
  rw [Finset.prod_Icc_succ_top (by omega), uline_succ]

lemma ufact_zero : ufact 0 = 1 := by
  unfold ufact
  rfl

lemma QQ_succ (j : ℕ) : QQ (j + 1) = QQ j * (1 - Polynomial.X ^ (2 * (j + 1))) := by
  unfold QQ
  rw [Finset.prod_Icc_succ_top (by omega), show 2 * (j + 1) = 2 * j + 1 + 1 by ring, uline_succ]

lemma QQ_zero : QQ 0 = 1 := by
  unfold QQ
  rfl

lemma one_sub_ne (a : ℕ) : (1 - Polynomial.X ^ (a + 1) : Polynomial ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 0) h
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_zero, zero_pow (Nat.succ_ne_zero a), sub_zero] at h1
  exact one_ne_zero h1

lemma ufact_ne (a : ℕ) : ufact a ≠ 0 := by
  induction a with
  | zero => rw [ufact_zero]; exact one_ne_zero
  | succ a ih => rw [ufact_succ]; exact mul_ne_zero ih (one_sub_ne a)

lemma QQ_ne (a : ℕ) : QQ a ≠ 0 := by
  induction a with
  | zero => rw [QQ_zero]; exact one_ne_zero
  | succ a ih =>
    rw [QQ_succ, show 2 * (a + 1) = 2 * a + 1 + 1 by ring]
    exact mul_ne_zero ih (one_sub_ne _)

/-- Closed forms for the coloured one-block sums. -/
lemma GG_closed : ∀ n b : ℕ, b ≤ n →
    GG n b 0 * (ufact b * QQ ((n - b) / 2)) = ufact n ∧
    (∀ j, n - b = 2 * j → GG n b 1 = Polynomial.X ^ j * GG n b 0) ∧
    (∀ j, n - b = 2 * j + 1 → GG n b 1 = 0) := by
  intro n
  induction n with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    refine ⟨?_, fun j hj => ?_, fun j hj => by omega⟩
    · rw [GG_top, ufact_zero, Nat.sub_self, Nat.zero_div, QQ_zero, one_mul, one_mul]
    · have : j = 0 := by omega
      rw [this, GG_top, GG_top, pow_zero, one_mul]
  | succ k ih =>
    intro b hb
    rcases eq_or_lt_of_le hb with hbk | hbk
    · subst hbk
      refine ⟨?_, fun j hj => ?_, fun j hj => by omega⟩
      · rw [GG_top, Nat.sub_self, Nat.zero_div, QQ_zero, one_mul, mul_one]
      · have : j = 0 := by omega
        rw [this, GG_top, GG_top, pow_zero, one_mul]
    have hbk' : b ≤ k := by omega
    obtain ⟨a1, a2, a3⟩ := ih b hbk'
    rcases Nat.even_or_odd' (k - b) with ⟨j, hj | hj⟩
    · -- the block has odd size `2 j + 1`
      have h1 := a2 j hj
      rw [hj, Nat.mul_div_cancel_left j (by norm_num)] at a1
      have hs : (-1 : ℤ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      cases b with
      | zero =>
        have hk : k = 2 * j := by omega
        subst hk
        refine ⟨?_, fun i hi => by omega, fun i hi => ?_⟩
        · rw [GG_rec_zero (Nat.zero_le 1), hs, Nat.sub_zero, h1,
            show (2 * j + 1 - 0) / 2 = j by omega, show 1 + (2 * j + 1) / 2 = j + 1 by omega,
            ufact_succ]
          rw [neg_one_smul]
          linear_combination (1 - Polynomial.X ^ (2 * j + 1)) * a1
        · rw [GG_rec_zero le_rfl, hs, Nat.sub_self, h1,
            show 0 + (2 * j + 1) / 2 = j by omega, neg_one_smul]
          ring
      | succ b =>
        obtain ⟨b1, b2, b3⟩ := ih b (by omega)
        have h2 := b3 j (by omega)
        have hkb : k - b = 2 * j + 1 := by omega
        rw [hkb, show (2 * j + 1) / 2 = j by omega] at b1
        have hk : k + 1 = b + 1 + 2 * j + 1 := by omega
        refine ⟨?_, fun i hi => by omega, fun i hi => ?_⟩
        · rw [GG_rec_succ hbk' (Nat.zero_le 1), hkb, hs, Nat.sub_zero, h1, h2,
            show (k + 1 - (b + 1)) / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
            ufact_succ k, hk, neg_one_smul, neg_one_smul, Nat.sub_zero]
          linear_combination (1 - Polynomial.X ^ (b + 1 + 2 * j + 1)) * a1
        · rw [GG_rec_succ hbk' le_rfl, hkb, hs, Nat.sub_self, h1,
            show (2 * j + 1 + 1 - 1) / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
            show b + 1 + 1 - 1 = b + 1 by omega, neg_one_smul, neg_one_smul]
          rw [ufact_succ] at a1
          have h3 : GG k b 0 = GG k (b + 1) 0 * (1 - Polynomial.X ^ (b + 1)) := by
            apply mul_right_cancel₀ (mul_ne_zero (ufact_ne b) (QQ_ne j))
            linear_combination b1 - a1
          rw [h3]
          ring
    · -- the block has even size `2 j + 2`
      have h1 := a3 j hj
      rw [hj, show (2 * j + 1) / 2 = j by omega] at a1
      have hs : (-1 : ℤ) ^ (2 * (j + 1)) = 1 := by rw [pow_mul]; norm_num
      cases b with
      | zero =>
        have hk : k = 2 * j + 1 := by omega
        have hk1 : k + 1 = 2 * (j + 1) := by omega
        have r0 : GG (k + 1) 0 0 = GG k 0 0 := by
          rw [GG_rec_zero (Nat.zero_le 1), Nat.sub_zero, h1, mul_zero, smul_zero, add_zero]
        have r1 : GG (k + 1) 0 1 = Polynomial.X ^ (j + 1) * GG k 0 0 := by
          rw [GG_rec_zero le_rfl, Nat.sub_self, h1, hk1, hs, one_smul, zero_add, zero_add,
            Nat.mul_div_cancel_left (j + 1) (by norm_num)]
        refine ⟨?_, fun i hi => ?_, fun i hi => by omega⟩
        · rw [r0, show (k + 1 - 0) / 2 = j + 1 by omega, QQ_succ, ufact_succ k, hk1]
          linear_combination (1 - Polynomial.X ^ (2 * (j + 1))) * a1
        · rw [r1, r0, show i = j + 1 by omega]
      | succ b =>
        obtain ⟨b1, b2, b3⟩ := ih b (by omega)
        have h2 := b2 (j + 1) (by omega)
        have hkb : k - b = 2 * (j + 1) := by omega
        rw [hkb, Nat.mul_div_cancel_left (j + 1) (by norm_num), QQ_succ] at b1
        rw [ufact_succ] at a1
        have hk : k + 1 = b + 1 + 2 * (j + 1) := by omega
        have r0 : GG (k + 1) (b + 1) 0 =
            Polynomial.X ^ (2 * (j + 1)) * GG k b 0 + GG k (b + 1) 0 := by
          rw [GG_rec_succ hbk' (Nat.zero_le 1), Nat.sub_zero, Nat.sub_zero, h1, h2, hkb, hs,
            one_smul, one_smul, mul_zero, add_zero,
            show (2 * (j + 1) + 1) / 2 = j + 1 by omega]
          ring
        have r1 : GG (k + 1) (b + 1) 1 = Polynomial.X ^ (j + 1) * GG k b 0 +
            Polynomial.X ^ (b + 1 + (j + 1)) * GG k (b + 1) 0 := by
          rw [GG_rec_succ hbk' le_rfl, Nat.sub_self, h1, hkb, hs,
            one_smul, one_smul, add_zero, show (2 * (j + 1) + 1 - 1) / 2 = j + 1 by omega,
            show (2 * (j + 1)) / 2 = j + 1 by omega, show b + 1 + 1 - 1 = b + 1 by omega]
        refine ⟨?_, fun i hi => ?_, fun i hi => by omega⟩
        · rw [r0, show (k + 1 - (b + 1)) / 2 = j + 1 by omega, QQ_succ, ufact_succ k,
            ufact_succ b, hk]
          linear_combination (Polynomial.X ^ (2 * (j + 1)) * (1 - Polynomial.X ^ (b + 1))) * b1 +
            (1 - Polynomial.X ^ (2 * (j + 1))) * a1
        · rw [r1, r0, show i = j + 1 by omega]
          have h3 : (1 - Polynomial.X ^ (2 * (j + 1))) * GG k b 0 =
              GG k (b + 1) 0 * (1 - Polynomial.X ^ (b + 1)) := by
            apply mul_right_cancel₀ (mul_ne_zero (ufact_ne b) (QQ_ne j))
            linear_combination b1 - a1
          linear_combination Polynomial.X ^ (j + 1) * h3

lemma AA_single {n m : ℕ} (hm : m < n) :
    AA n {m} * (ufact m * QQ ((n - m) / 2)) = ufact n := by
  rw [← (GG_closed n m hm.le).1]
  congr 1
  unfold AA GG
  have h1 : VV n {m} = UU n m := by
    ext σ
    rw [mem_VV, mem_UU]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h i hi him
      by_contra hc
      have h1 := step_ne σ i
      exact him (Finset.mem_singleton.mp (h i hi (by omega)))
    · intro h i hi hd
      rw [Finset.mem_singleton]
      by_contra hc
      have := h i hi hc
      omega
  have h2 : col m 0 = par := by
    funext x
    unfold col par
    split_ifs <;> omega
  rw [h1, h2]

/-- One step of the fold in `alphaDenom`. -/
noncomputable def stp (acc : Polynomial ℤ) (p : ℕ × ℕ) : Polynomial ℤ :=
  acc * ∏ s ∈ Finset.Icc 1 ((p.2 - p.1) / 2), uline (2 * s)

lemma AA_list : ∀ (l : List ℕ) (i1 n : ℕ), (i1 :: l).Pairwise (· < ·) → (∀ x ∈ i1 :: l, x < n) →
    ufact i1 * ((i1 :: l).zip (l ++ [n])).foldl stp 1 * AA n (i1 :: l).toFinset = ufact n := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro i1 n _ hn
    have h1 := AA_single (hn i1 List.mem_cons_self)
    have h2 : [i1].toFinset = {i1} := rfl
    rw [h2, ← h1]
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
      List.foldl_nil, stp, one_mul]
    unfold QQ
    ring
  | append_singleton l m ih =>
    intro i1 n hp hn
    rw [← List.cons_append] at hp hn ⊢
    have hp' := List.pairwise_append.mp hp
    have hlt : ∀ x ∈ i1 :: l, x < m := fun x hx => hp'.2.2 x hx m (List.mem_singleton.mpr rfl)
    have hm : m < n := hn m (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h1 := ih i1 m hp'.1 hlt
    have h2 := AA_single hm
    have h3 : (i1 :: l ++ [m]).toFinset = insert m (i1 :: l).toFinset := by
      ext x
      simp only [List.mem_toFinset, List.mem_append, Finset.mem_insert, List.mem_singleton]
      exact or_comm
    have h4 : (i1 :: l ++ [m]).zip (l ++ [m] ++ [n]) = (i1 :: l).zip (l ++ [m]) ++ [(m, n)] := by
      rw [List.zip_append (by simp)]
      rfl
    rw [h3, AA_fac hm _ (fun j hj => hlt j (List.mem_toFinset.mp hj)), h4, List.foldl_append,
      ← h2, ← h1]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [stp]
    unfold QQ
    ring

lemma alphaDenom_AA (n : ℕ) (I : Finset (Fin n)) (hI : I.Nonempty) :
    alphaDenom n I * AA n (I.image Fin.val) = ufact n := by
  have hmem : ∀ x, x ∈ (I.image Fin.val).sort (· ≤ ·) ↔ x ∈ I.image Fin.val :=
    fun x => Finset.mem_sort _
  have hpw : ((I.image Fin.val).sort (· ≤ ·)).Pairwise (· < ·) := (I.image Fin.val).sortedLT_sort.pairwise
  have hfs : ((I.image Fin.val).sort (· ≤ ·)).toFinset = I.image Fin.val :=
    Finset.sort_toFinset _ _
  have hlt : ∀ x ∈ (I.image Fin.val).sort (· ≤ ·), x < n := by
    intro x hx
    rw [hmem, Finset.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  unfold alphaDenom
  simp only
  generalize hl : (I.image Fin.val).sort (· ≤ ·) = l at *
  cases l with
  | nil =>
    exfalso
    obtain ⟨y, hy⟩ := hI
    have := (hmem y.1).mpr (Finset.mem_image_of_mem _ hy)
    exact List.not_mem_nil this
  | cons i1 rest =>
    rw [← hfs]
    exact AA_list rest i1 n hpw hlt

lemma sum_idx (n : ℕ) (f : ℤ → ℤ) :
    ∑ x : SignedIdx n, f x.1 = ∑ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, f x :=
  Finset.sum_coe_sort ((Finset.Icc (-(n : ℤ)) n).erase 0) f

lemma Ltilde_eq (n : ℕ) (w : SignedPerm n) : Ltilde n w = LL n par (phi n w) / 2 := by
  have hB := phi_BZ n w
  unfold Ltilde
  congr 1
  have h0 := hB.zero
  have hz : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by
    rw [Finset.mem_Icc]
    omega
  obtain ⟨T, hT⟩ : ∃ T : ℤ → ℤ → ℤ, T = fun x y =>
    if x < y ∧ phi n w y < phi n w x ∧ par x ≠ par y then (1 : ℤ) else 0 := ⟨_, rfl⟩
  have h1 : (LL n par (phi n w) : ℤ) =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) n, ∑ y ∈ Finset.Icc (-(n : ℤ)) n, T x y := by
    rw [LL_cast, Finset.sum_product, hT]
  have h2 : (((Finset.univ : Finset (SignedIdx n × SignedIdx n)).filter fun xy =>
      xy.1.1 < xy.2.1 ∧ (w.1 xy.2).1 < (w.1 xy.1).1 ∧ xy.1.1 % 2 ≠ xy.2.1 % 2).card : ℤ) =
      ∑ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, ∑ y ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, T x y := by
    rw [← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
    rw [← sum_idx n (fun x => ∑ y ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, T x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_idx n (fun y => T x.1 y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hT]
    simp only [phi_coe]
    rfl
  have h3 : (((Finset.univ : Finset (SignedIdx n)).filter fun x =>
      x.1 % 2 ≠ 0 ∧ ((x.1 < 0 ∧ 0 < (w.1 x).1) ∨ (0 < x.1 ∧ (w.1 x).1 < 0))).card : ℤ) =
      ∑ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, (T x 0 + T 0 x) := by
    rw [← Finset.sum_boole, ← sum_idx n (fun x => T x 0 + T 0 x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hT]
    simp only [phi_coe, h0, par]
    split_ifs <;> omega
  have h4 : T 0 0 = 0 := by
    rw [hT]
    simp only [lt_irrefl, false_and, if_false]
  have h5 : (LL n par (phi n w) : ℤ) =
      ∑ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, ∑ y ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, T x y +
      ∑ x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, (T x 0 + T 0 x) := by
    rw [h1, ← Finset.add_sum_erase _ _ hz, ← Finset.add_sum_erase _ _ hz, h4,
      Finset.sum_congr rfl (fun x _ => (Finset.add_sum_erase _ (fun y => T x y) hz).symm),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [← h2, ← h3] at h5
  exact_mod_cast h5.symm

lemma sum_transfer (n : ℕ) (I : Finset (Fin n)) (S : Finset (SignedPerm n))
    (hS : ∀ w, w ∈ S ↔ ∀ i : Fin n, coxeterLength n (w * gen n i) < coxeterLength n w → i ∈ I) :
    ∑ w ∈ S, (-1 : ℤ) ^ coxeterLength n w • (Polynomial.X : Polynomial ℤ) ^ Ltilde n w =
      AA n (I.image Fin.val) := by
  unfold AA
  refine Finset.sum_nbij (phi n) ?_ ?_ ?_ ?_
  · intro w hw
    rw [hS] at hw
    rw [mem_VV]
    refine ⟨phi_BZ n w, fun i hi hd => ?_⟩
    have h1 := hw ⟨i, hi⟩ ((descent_iff n w ⟨i, hi⟩).mpr hd)
    exact Finset.mem_image_of_mem Fin.val h1
  · intro v _ w _ h
    exact phi_inj n h
  · intro σ hσ
    rw [Finset.mem_coe, mem_VV] at hσ
    obtain ⟨w, rfl⟩ := phi_surj n σ hσ.1
    refine ⟨w, ?_, rfl⟩
    rw [Finset.mem_coe, hS]
    intro i hi
    have h1 := hσ.2 i.1 i.2 ((descent_iff n w i).mp hi)
    rw [Finset.mem_image] at h1
    obtain ⟨y, hy, he⟩ := h1
    rwa [← Fin.ext he]
  · intro w _
    rw [coxeterLength_eq, Ltilde_eq]
    rfl

lemma mem_filter_any {α : Type*} (S : Finset α) (p : α → Prop) (d : DecidablePred p) (a : α) :
    a ∈ @Finset.filter α p d S ↔ a ∈ S ∧ p a := Finset.mem_filter

lemma mem_univ_any {α : Type*} (f : Fintype α) (a : α) : a ∈ @Finset.univ α f := Finset.mem_univ a

end Mo20626Corrected

open OMA.S_mo_20626 Mo20626Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_20626.main := by
  intro n _ I hI
  refine (alphaDenom_AA n I hI).symm.trans (congrArg _ (sum_transfer n I _ fun w => ?_).symm)
  exact (mem_filter_any _ _ _ w).trans (and_iff_right (mem_univ_any _ w))
