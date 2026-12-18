import OMAStatements.S_oeis_a001250

import Mathlib

/-!
# A001250: Gladkovskii's continued fraction for the g.f. of a(n+1)

Andre's recurrence for alternating permutations gives 2u' = 1 + u^2 for the e.g.f.; the functions
u' (u-1)^k / k! produce the J-fraction array with b_k = k+1, lambda_k = k(k+1)/2, and T_k is built from it.
-/

namespace A001250Corrected
open OMA.S_oeis_a001250 PowerSeries

open Classical
def p146Tri (a b c : ℕ) : Prop := (a < b ∧ c < b) ∨ (b < a ∧ b < c)

def p146Zz (l : List ℕ) : Prop :=
  ∀ i (h : i + 2 < l.length), p146Tri l[i] l[i + 1] l[i + 2]

def p146Up (l : List ℕ) : Prop := p146Zz l ∧ ∀ h : 1 < l.length, l[0] < l[1]

def p146Dn (l : List ℕ) : Prop := p146Zz l ∧ ∀ h : 1 < l.length, l[1] < l[0]

theorem p146_zz_cons3 (a b c : ℕ) (t : List ℕ) :
    p146Zz (a :: b :: c :: t) ↔ p146Tri a b c ∧ p146Zz (b :: c :: t) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp at hi ⊢; omega)
    simpa using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simp at hi ⊢; omega)
      simpa using this

theorem p146_zz_short (l : List ℕ) (h : l.length ≤ 2) : p146Zz l := by
  intro i hi; omega

theorem p146_tri_symm (a b c : ℕ) : p146Tri a b c ↔ p146Tri c b a := by
  unfold p146Tri; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> omega

/-- the maximum at the front -/
theorem p146_zz_max_front (M : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x < M) :
    p146Zz (M :: R) ↔ p146Up R := by
  match R, hR with
  | [], _ => exact ⟨fun _ => ⟨p146_zz_short _ (by simp), fun h => by simp at h⟩,
      fun _ => p146_zz_short _ (by simp)⟩
  | [r], _ => exact ⟨fun _ => ⟨p146_zz_short _ (by simp), fun h => by simp at h⟩,
      fun _ => p146_zz_short _ (by simp)⟩
  | r :: s :: t, hR =>
    have hr : r < M := hR r (by simp)
    rw [p146_zz_cons3]
    unfold p146Up p146Tri
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun _ => by simp; omega⟩
    · rintro ⟨h1, h2⟩
      have := h2 (by simp)
      simp at this
      exact ⟨by omega, h1⟩

/-- a peak at `M` in second position -/
theorem p146_zz_peak (a M : ℕ) (R : List ℕ) (ha : a < M) (hR : ∀ x ∈ R, x < M) :
    p146Zz (a :: M :: R) ↔ p146Zz (M :: R) := by
  match R, hR with
  | [], _ => exact ⟨fun _ => p146_zz_short _ (by simp), fun _ => p146_zz_short _ (by simp)⟩
  | r :: t, hR =>
    have hr : r < M := hR r (by simp)
    rw [p146_zz_cons3]
    unfold p146Tri
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Or.inl ⟨ha, hr⟩, h⟩

theorem p146_zz_split (M : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, x < M) :
    ∀ L : List ℕ, (∀ x ∈ L, x < M) →
      (p146Zz (L ++ M :: R) ↔ p146Zz (L ++ [M]) ∧ p146Zz (M :: R))
  | [], _ => by simp [p146_zz_short [M] (by simp)]
  | [a], hL => by
      have ha : a < M := hL a (by simp)
      simp only [List.cons_append, List.nil_append]
      rw [p146_zz_peak a M R ha hR]
      exact ⟨fun h => ⟨p146_zz_short _ (by simp), h⟩, fun h => h.2⟩
  | [a, b], hL => by
      have hb : b < M := hL b (by simp)
      simp only [List.cons_append, List.nil_append]
      rw [p146_zz_cons3, p146_zz_cons3, p146_zz_peak b M R hb hR]
      exact ⟨fun h => ⟨⟨h.1, p146_zz_short _ (by simp)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  | a :: b :: c :: t, hL => by
      have ih := p146_zz_split M R hR (b :: c :: t) (fun x hx => hL x (by simp_all))
      simp only [List.cons_append] at ih ⊢
      rw [p146_zz_cons3, p146_zz_cons3, ih]
      tauto

theorem p146_get_eq (l : List ℕ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (e : i = j) :
    l[i] = l[j] := by subst e; rfl

theorem p146_zz_reverse_imp (l : List ℕ) (h : p146Zz l) : p146Zz l.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  have := h (l.length - 3 - i) (by omega)
  simp only [List.getElem_reverse]
  rw [p146_tri_symm]
  rw [p146_get_eq l _ _ (show l.length - 1 - i = l.length - 3 - i + 2 by omega),
    p146_get_eq l _ _ (show l.length - 1 - (i + 1) = l.length - 3 - i + 1 by omega),
    p146_get_eq l _ _ (show l.length - 1 - (i + 2) = l.length - 3 - i by omega)]
  exact this

theorem p146_zz_reverse (l : List ℕ) : p146Zz l.reverse ↔ p146Zz l :=
  ⟨fun h => by simpa using p146_zz_reverse_imp _ h, p146_zz_reverse_imp l⟩

/-- monotone and antitone value maps -/
theorem p146_tri_map (f : ℕ → ℕ) (a b c : ℕ)
    (hab : f a < f b ↔ a < b) (hcb : f c < f b ↔ c < b)
    (hba : f b < f a ↔ b < a) (hbc : f b < f c ↔ b < c) :
    p146Tri (f a) (f b) (f c) ↔ p146Tri a b c := by
  unfold p146Tri; rw [hab, hcb, hba, hbc]

theorem p146_tri_anti (f : ℕ → ℕ) (a b c : ℕ)
    (hab : f a < f b ↔ b < a) (hcb : f c < f b ↔ b < c)
    (hba : f b < f a ↔ a < b) (hbc : f b < f c ↔ c < b) :
    p146Tri (f a) (f b) (f c) ↔ p146Tri a b c := by
  unfold p146Tri; rw [hab, hcb, hba, hbc]; tauto

theorem p146_zz_map_mono (f : ℕ → ℕ) (l : List ℕ)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ x < y) :
    p146Zz (l.map f) ↔ p146Zz l := by
  unfold p146Zz
  simp only [List.length_map, List.getElem_map]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  apply p146_tri_map <;> apply hf <;> apply List.getElem_mem

theorem p146_zz_map_anti (f : ℕ → ℕ) (l : List ℕ)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ y < x) :
    p146Zz (l.map f) ↔ p146Zz l := by
  unfold p146Zz
  simp only [List.length_map, List.getElem_map]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  apply p146_tri_anti <;> apply hf <;> apply List.getElem_mem

theorem p146_up_map_mono (f : ℕ → ℕ) (l : List ℕ)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ x < y) :
    p146Up (l.map f) ↔ p146Up l := by
  unfold p146Up
  rw [p146_zz_map_mono f l hf]
  simp only [List.length_map, List.getElem_map]
  refine and_congr Iff.rfl (forall_congr' fun h => ?_)
  apply hf <;> apply List.getElem_mem

theorem p146_up_map_anti (f : ℕ → ℕ) (l : List ℕ)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ y < x) :
    p146Up (l.map f) ↔ p146Dn l := by
  unfold p146Up p146Dn
  rw [p146_zz_map_anti f l hf]
  simp only [List.length_map, List.getElem_map]
  refine and_congr Iff.rfl (forall_congr' fun h => ?_)
  apply hf <;> apply List.getElem_mem

/-! arrangements of a finite set -/

noncomputable def p146Arr (A : Finset ℕ) : Finset (List ℕ) := A.toList.permutations.toFinset

theorem p146_mem_arr (A : Finset ℕ) (l : List ℕ) :
    l ∈ p146Arr A ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ A := by
  unfold p146Arr
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (Finset.nodup_toList A), fun x => by rw [h.mem_iff, Finset.mem_toList]⟩
  · rintro ⟨hn, hm⟩
    exact (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList A)).2 (fun x => by
      rw [hm, Finset.mem_toList])

theorem p146_card_arr (A : Finset ℕ) : (p146Arr A).card = A.card.factorial := by
  unfold p146Arr
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList A)),
    List.length_permutations, Finset.length_toList]

theorem p146_length_arr (A : Finset ℕ) (l : List ℕ) (h : l ∈ p146Arr A) : l.length = A.card := by
  rw [p146_mem_arr] at h
  have : l.toFinset = A := by ext x; rw [List.mem_toFinset, h.2]
  rw [← this, List.toFinset_card_of_nodup h.1]

theorem p146_bij (A B : Finset ℕ) (φ : List ℕ → List ℕ)
    (hinj : ∀ l₁ ∈ p146Arr A, ∀ l₂ ∈ p146Arr A, φ l₁ = φ l₂ → l₁ = l₂)
    (hmap : ∀ l ∈ p146Arr A, φ l ∈ p146Arr B) (hc : A.card = B.card)
    (P Q : List ℕ → Prop) (hPQ : ∀ l ∈ p146Arr A, Q (φ l) ↔ P l) :
    ((p146Arr A).filter P).card = ((p146Arr B).filter Q).card := by
  have himg : (p146Arr A).image φ = p146Arr B := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      exact hmap l hl
    · rw [Finset.card_image_of_injOn (fun l₁ h₁ l₂ h₂ e => hinj l₁ h₁ l₂ h₂ e), p146_card_arr,
        p146_card_arr, hc]
  rw [← himg, Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    exact Finset.filter_congr (fun l hl => (hPQ l hl).symm)
  · intro l₁ h₁ l₂ h₂ e
    exact hinj l₁ (Finset.mem_filter.1 h₁).1 l₂ (Finset.mem_filter.1 h₂).1 e

theorem p146_map_inj (A : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f A) :
    ∀ l₁ l₂ : List ℕ, (∀ x ∈ l₁, x ∈ A) → (∀ x ∈ l₂, x ∈ A) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp at e
  | _ :: _, [], _, _, e => by simp at e
  | a :: s, b :: t, h₁, h₂, e => by
      simp only [List.map_cons, List.cons.injEq] at e
      have hab : a = b := hf (by simpa using h₁ a (by simp)) (by simpa using h₂ b (by simp)) e.1
      rw [hab, p146_map_inj A f hf s t (fun x hx => h₁ x (by simp [hx]))
        (fun x hx => h₂ x (by simp [hx])) e.2]

noncomputable def p146U (n : ℕ) : ℕ := ((p146Arr (Finset.range n)).filter p146Up).card

theorem p146_up_card (A : Finset ℕ) : ((p146Arr A).filter p146Up).card = p146U A.card := by
  unfold p146U
  symm
  set n := A.card with hn
  let e := A.orderEmbOfFin hn.symm
  let f : ℕ → ℕ := fun i => if h : i < n then e ⟨i, h⟩ else 0
  have hlt : ∀ x ∈ Finset.range n, ∀ y ∈ Finset.range n, f x < f y ↔ x < y := by
    intro x hx y hy
    rw [Finset.mem_range] at hx hy
    simp only [f, dif_pos hx, dif_pos hy, e.lt_iff_lt, Fin.mk_lt_mk]
  have hinj : Set.InjOn f (Finset.range n) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · have := (hlt x hx y hy).2 h; omega
    · exact h
    · have := (hlt y hy x hx).2 h; omega
  apply p146_bij (Finset.range n) A (List.map f)
  · intro l₁ h₁ l₂ h₂ e
    exact p146_map_inj _ f hinj l₁ l₂ (fun x hx => ((p146_mem_arr _ _).1 h₁).2 x |>.1 hx)
      (fun x hx => ((p146_mem_arr _ _).1 h₂).2 x |>.1 hx) e
  · intro l hl
    rw [p146_mem_arr] at hl ⊢
    refine ⟨(List.nodup_map_iff_inj_on hl.1).2 (fun x hx y hy e =>
      hinj (by simpa using (hl.2 x).1 hx) (by simpa using (hl.2 y).1 hy) e), fun x => ?_⟩
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < n := by simpa using (hl.2 i).1 hi
      simp only [f, dif_pos hi']
      exact A.orderEmbOfFin_mem hn.symm _
    · intro hx
      obtain ⟨⟨i, hi⟩, hix⟩ : ∃ i, e i = x := by
        have := (A.orderIsoOfFin hn.symm).surjective ⟨x, hx⟩
        obtain ⟨i, hi⟩ := this
        exact ⟨i, by rw [← Finset.coe_orderIsoOfFin_apply]; exact congrArg Subtype.val hi⟩
      exact ⟨i, (hl.2 i).2 (by simpa using hi), by simp only [f, dif_pos hi]; exact hix⟩
  · simp only [Finset.card_range]; exact hn
  · intro l hl
    apply p146_up_map_mono
    intro x hx y hy
    exact hlt x (((p146_mem_arr _ _).1 hl).2 x |>.1 hx) y (((p146_mem_arr _ _).1 hl).2 y |>.1 hy)

noncomputable def p146Dc (n : ℕ) : ℕ := ((p146Arr (Finset.range n)).filter p146Dn).card

theorem p146_dn_eq_up (n : ℕ) : p146Dc n = p146U n := by
  unfold p146Dc p146U
  apply p146_bij (Finset.range n) (Finset.range n) (List.map fun x => n - 1 - x)
  · intro l₁ h₁ l₂ h₂ e
    refine p146_map_inj (Finset.range n) _ ?_ l₁ l₂
      (fun x hx => ((p146_mem_arr _ _).1 h₁).2 x |>.1 hx)
      (fun x hx => ((p146_mem_arr _ _).1 h₂).2 x |>.1 hx) e
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    simp only at hxy
    omega
  · intro l hl
    rw [p146_mem_arr] at hl ⊢
    refine ⟨(List.nodup_map_iff_inj_on hl.1).2 (fun x hx y hy e => ?_), fun x => ?_⟩
    · have := (hl.2 x).1 hx; have := (hl.2 y).1 hy
      simp only [Finset.mem_range] at *
      omega
    · rw [List.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have := (hl.2 y).1 hy
        simp only [Finset.mem_range] at this
        omega
      · intro hx
        exact ⟨n - 1 - x, (hl.2 _).2 (by simp only [Finset.mem_range]; omega), by omega⟩
  · rfl
  · intro l hl
    apply p146_up_map_anti
    intro x hx y hy
    have := ((p146_mem_arr _ _).1 hl).2 x |>.1 hx
    have := ((p146_mem_arr _ _).1 hl).2 y |>.1 hy
    simp only [Finset.mem_range] at *
    omega

theorem p146_zz_ud (n : ℕ) (hn : 2 ≤ n) :
    ((p146Arr (Finset.range n)).filter p146Zz).card = p146U n + p146Dc n := by
  unfold p146U p146Dc
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    apply Finset.filter_congr
    intro l hl
    have hlen := p146_length_arr _ l hl
    rw [Finset.card_range] at hlen
    have hnd := ((p146_mem_arr _ _).1 hl).1
    have h1 : 1 < l.length := by omega
    have h01 : l[0] ≠ l[1] := by
      intro e
      have := (List.Nodup.getElem_inj_iff hnd).1 e
      omega
    unfold p146Up p146Dn
    constructor
    · intro hz
      rcases Nat.lt_or_gt_of_ne h01 with h | h
      · exact Or.inl ⟨hz, fun _ => h⟩
      · exact Or.inr ⟨hz, fun _ => h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · rw [Finset.disjoint_filter]
    intro l hl hu hd
    have hlen := p146_length_arr _ l hl
    rw [Finset.card_range] at hlen
    have h1 : 1 < l.length := by omega
    have := hu.2 h1
    have := hd.2 h1
    omega

theorem p146_mem_split (L R : List ℕ) (M x : ℕ) : x ∈ L ++ M :: R ↔ x ∈ L ∨ x = M ∨ x ∈ R := by
  simp

theorem p146_max_split (n : ℕ) :
    ((p146Arr (Finset.range (n + 1))).filter p146Zz).card =
      ∑ S ∈ (Finset.range n).powerset,
        ((p146Arr S).filter (fun L => p146Zz (L ++ [n]))).card *
          ((p146Arr (Finset.range n \ S)).filter p146Up).card := by
  simp_rw [← Finset.card_product]
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun x _ => x.2.1 ++ n :: x.2.2)
  · rintro ⟨S, L, R⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, Finset.mem_filter] at hx
    obtain ⟨hS, ⟨hL, hzL⟩, ⟨hR, huR⟩⟩ := hx
    rw [p146_mem_arr] at hL hR
    have hLn : ∀ x ∈ L, x < n := fun x hx => by simpa using hS ((hL.2 x).1 hx)
    have hRn : ∀ x ∈ R, x < n := fun x hx => by
      have := (hR.2 x).1 hx
      simp only [Finset.mem_sdiff, Finset.mem_range] at this
      exact this.1
    simp only [Finset.mem_filter]
    refine ⟨(p146_mem_arr _ _).2 ⟨?_, fun x => ?_⟩, ?_⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨hL.1, ⟨fun h => by have := hRn n h; omega, hR.1⟩, fun a ha b hb => ?_⟩
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have := hLn a ha; omega
      · intro e
        subst e
        have h1 := (hL.2 a).1 ha
        have h2 := (hR.2 a).1 hb
        simp only [Finset.mem_sdiff] at h2
        exact h2.2 h1
    · rw [p146_mem_split, Finset.mem_range, hL.2, hR.2, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · rintro (h | h | h)
        · have := hS h; simp only [Finset.mem_range] at this; omega
        · omega
        · omega
      · intro hx
        by_cases hxn : x = n
        · exact Or.inr (Or.inl hxn)
        · by_cases hxS : x ∈ S
          · exact Or.inl hxS
          · exact Or.inr (Or.inr ⟨by omega, hxS⟩)
    · rw [p146_zz_split n R hRn L hLn, p146_zz_max_front n R hRn]
      exact ⟨hzL, huR⟩
  · rintro ⟨S₁, L₁, R₁⟩ h₁ ⟨S₂, L₂, R₂⟩ h₂ e
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, Finset.mem_filter,
      p146_mem_arr] at h₁ h₂
    simp only at e
    have hn1 : n ∉ L₁ := fun h => by
      have := h₁.1 ((h₁.2.1.1.2 n).1 h); simp at this
    have hn2 : n ∉ R₁ := fun h => by
      have := (h₁.2.2.1.2 n).1 h; simp at this
    rw [List.append_cons_inj_of_notMem hn1 hn2] at e
    obtain ⟨rfl, -, rfl⟩ := e
    have : S₁ = S₂ := by
      ext x; rw [← h₁.2.1.1.2, ← h₂.2.1.1.2]
    subst this
    rfl
  · intro l hl
    simp only [Finset.mem_filter, p146_mem_arr] at hl
    obtain ⟨⟨hnd, hmem⟩, hz⟩ := hl
    obtain ⟨L, R, rfl⟩ := List.append_of_mem ((hmem n).2 (by simp))
    rw [List.nodup_append, List.nodup_cons] at hnd
    obtain ⟨hLnd, ⟨hnR, hRnd⟩, hdis⟩ := hnd
    have hnL : n ∉ L := fun h => hdis n h n (by simp) rfl
    have hLn : ∀ x ∈ L, x < n := fun x hx => by
      have := (hmem x).1 (by simp [hx])
      have : x ≠ n := fun e => hnL (e ▸ hx)
      simp only [Finset.mem_range] at *
      omega
    have hRn : ∀ x ∈ R, x < n := fun x hx => by
      have := (hmem x).1 (by simp [hx])
      have : x ≠ n := fun e => hnR (e ▸ hx)
      simp only [Finset.mem_range] at *
      omega
    rw [p146_zz_split n R hRn L hLn, p146_zz_max_front n R hRn] at hz
    refine ⟨⟨L.toFinset, L, R⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, Finset.mem_filter,
      p146_mem_arr]
    refine ⟨fun x hx => by simpa using hLn x (List.mem_toFinset.1 hx), ⟨⟨hLnd, fun x => by
      rw [List.mem_toFinset]⟩, hz.1⟩, ⟨⟨hRnd, fun x => ?_⟩, hz.2⟩⟩
    rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
    constructor
    · intro hx
      exact ⟨hRn x hx, fun h => hdis x h x (by simp [hx]) rfl⟩
    · rintro ⟨h1, h2⟩
      have := (hmem x).2 (by simp only [Finset.mem_range]; omega)
      rw [p146_mem_split] at this
      rcases this with h | h | h
      · exact absurd h h2
      · omega
      · exact h

theorem p146_rev_card (S : Finset ℕ) (M : ℕ) (hS : ∀ x ∈ S, x < M) :
    ((p146Arr S).filter (fun L => p146Zz (L ++ [M]))).card = p146U S.card := by
  rw [← p146_up_card]
  refine p146_bij S S List.reverse ?_ ?_ rfl _ _ ?_
  · intro l₁ _ l₂ _ e
    exact List.reverse_injective e
  · intro l hl
    rw [p146_mem_arr] at hl ⊢
    exact ⟨List.nodup_reverse.2 hl.1, fun x => by rw [List.mem_reverse, hl.2]⟩
  · intro l hl
    rw [← p146_zz_reverse (l ++ [M])]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [p146_zz_max_front M l.reverse (fun x hx =>
      hS x (((p146_mem_arr _ _).1 hl).2 x |>.1 (List.mem_reverse.1 hx)))]

theorem p146_andre_nat (n : ℕ) :
    ((p146Arr (Finset.range (n + 1))).filter p146Zz).card =
      ∑ i ∈ Finset.range (n + 1), n.choose i * (p146U i * p146U (n - i)) := by
  rw [p146_max_split]
  have h : ∀ S ∈ (Finset.range n).powerset,
      ((p146Arr S).filter (fun L => p146Zz (L ++ [n]))).card *
        ((p146Arr (Finset.range n \ S)).filter p146Up).card =
      p146U S.card * p146U (n - S.card) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [p146_rev_card S n (fun x hx => by simpa using hS hx), p146_up_card,
      Finset.card_sdiff_of_subset hS, Finset.card_range]
  rw [Finset.sum_congr rfl h,
    Finset.sum_powerset_apply_card (fun m => p146U m * p146U (n - m)), Finset.card_range]
  simp only [smul_eq_mul]

theorem p146_alt_iff (n : ℕ) (p : Equiv.Perm (Fin n)) :
    Alternating p ↔ p146Zz (List.ofFn fun i => ((p i : Fin n) : ℕ)) := by
  unfold Alternating p146Zz p146Tri
  simp only [List.length_ofFn, List.getElem_ofFn, Fin.lt_def]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ rfl rfl
  · rintro h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hji hkj
    simp only at hji hkj
    subst hji hkj
    exact h i hk

theorem p146_card_alt (n : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) // Alternating p} =
      ((p146Arr (Finset.range n)).filter p146Zz).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let ψ : Equiv.Perm (Fin n) → List ℕ := fun p => List.ofFn fun i => ((p i : Fin n) : ℕ)
  have hψ : Function.Injective ψ := by
    intro p q e
    have := List.ofFn_injective e
    ext i
    exact congrFun this i
  have hmem : ∀ p, ψ p ∈ p146Arr (Finset.range n) := by
    intro p
    rw [p146_mem_arr]
    refine ⟨List.nodup_ofFn.2 (fun i j e => p.injective (Fin.ext e)), fun x => ?_⟩
    rw [List.mem_ofFn, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (p i).2
    · intro hx
      exact ⟨p.symm ⟨x, hx⟩, by simp⟩
  have himg : Finset.univ.image ψ = p146Arr (Finset.range n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      rw [Finset.mem_image] at hl
      obtain ⟨p, -, rfl⟩ := hl
      exact hmem p
    · rw [Finset.card_image_of_injective _ hψ, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, p146_card_arr, Finset.card_range]
  rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ hψ]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact p146_alt_iff n p

theorem p146_U_small (n : ℕ) (hn : n ≤ 1) : p146U n = 1 := by
  unfold p146U
  rw [Finset.filter_true_of_mem, p146_card_arr, Finset.card_range]
  · interval_cases n <;> rfl
  · intro l hl
    have := p146_length_arr _ l hl
    rw [Finset.card_range] at this
    exact ⟨p146_zz_short l (by omega), fun h => by omega⟩

theorem p146_count_succ (n : ℕ) (hn : 1 ≤ n) : count (n + 1) = 2 * p146U (n + 1) := by
  unfold count
  rw [if_neg (by omega), p146_card_alt, p146_zz_ud _ (by omega), p146_dn_eq_up]
  ring

theorem p146_andre (n : ℕ) (hn : 1 ≤ n) :
    2 * p146U (n + 1) = ∑ i ∈ Finset.range (n + 1), n.choose i * (p146U i * p146U (n - i)) := by
  rw [← p146_andre_nat, p146_zz_ud _ (by omega), p146_dn_eq_up]
  ring


noncomputable def p146u (e : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk fun n => e n / (n.factorial : ℚ)

theorem p146_sum_conv (e : ℕ → ℚ) (N : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        PowerSeries.coeff p.1 (p146u e) * PowerSeries.coeff p.2 (p146u e)) =
      (∑ i ∈ Finset.range (N + 1), (N.choose i : ℚ) * (e i * e (N - i))) / (N.factorial : ℚ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (p146u e) * PowerSeries.coeff j (p146u e)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ N := by rw [Finset.mem_range] at hi; omega
  simp only [p146u, PowerSeries.coeff_mk]
  rw [Nat.cast_choose ℚ hle]
  have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((N - i).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem p146_ode (e : ℕ → ℚ) (h0 : e 0 = 1) (h1 : e 1 = 1)
    (hA : ∀ n, 1 ≤ n →
      2 * e (n + 1) = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (e i * e (n - i))) :
    2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2 := by
  ext n
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, map_add,
    pow_two, PowerSeries.coeff_mul, p146_sum_conv]
  rcases n with _ | n
  · simp [p146u, h0, h1]
    norm_num
  · rw [← hA (n + 1) (by omega)]
    simp only [p146u, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n),
      zero_add, Nat.factorial_succ]
    push_cast
    have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp

section
variable (e : ℕ → ℚ)

noncomputable def p146f : PowerSeries ℚ := PowerSeries.derivative ℚ (p146u e)

noncomputable def p146psi (k : ℕ) : PowerSeries ℚ := p146f e * (p146u e - 1) ^ k

theorem p146_half : (PowerSeries.C (1 / 2 : ℚ) : PowerSeries ℚ) * 2 = 1 := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num

theorem p146_df (hode : 2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2) :
    PowerSeries.derivative ℚ (p146f e) = p146u e * p146f e := by
  rw [two_mul] at hode
  have h := congrArg (PowerSeries.derivative ℚ) hode
  rw [map_add, map_add, Derivation.map_one_eq_zero, Derivation.leibniz_pow, zero_add] at h
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
  unfold p146f
  linear_combination (PowerSeries.C (1 / 2 : ℚ)) * h -
    (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ (p146u e)) -
      p146u e * PowerSeries.derivative ℚ (p146u e)) * p146_half

theorem p146_dpsi0 (hode : 2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2) :
    PowerSeries.derivative ℚ (p146psi e 0) = p146psi e 0 + p146psi e 1 := by
  unfold p146psi
  rw [pow_zero, mul_one, p146_df e hode]
  ring

theorem p146_dpsi (hode : 2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2) (k : ℕ) :
    PowerSeries.C (2 : ℚ) * PowerSeries.derivative ℚ (p146psi e (k + 1)) =
      PowerSeries.C (2 * ((k : ℚ) + 1)) * p146psi e k +
        PowerSeries.C (2 * ((k : ℚ) + 2)) * p146psi e (k + 1) +
          PowerSeries.C ((k : ℚ) + 3) * p146psi e (k + 2) := by
  have hdu : PowerSeries.derivative ℚ (p146u e) = p146f e := rfl
  rw [hdu] at hode
  unfold p146psi
  rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero, sub_zero,
    p146_df e (by rw [hdu]; exact hode), hdu]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul, map_add, map_natCast,
    map_ofNat, map_one]
  push_cast
  linear_combination ((k : PowerSeries ℚ) + 1) * p146f e * (p146u e - 1) ^ k * hode

theorem p146_coeff_add (n : ℕ) (a b : PowerSeries ℚ) :
    PowerSeries.coeff n (a + b) = PowerSeries.coeff n a + PowerSeries.coeff n b := map_add _ _ _

theorem p146_coeff_sub (n : ℕ) (a b : PowerSeries ℚ) :
    PowerSeries.coeff n (a - b) = PowerSeries.coeff n a - PowerSeries.coeff n b := map_sub _ _ _

noncomputable def p146m (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (p146psi e k) / (k.factorial : ℚ)

theorem p146_rec0 (hode : 2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2) (n : ℕ) :
    p146m e (n + 1) 0 = p146m e n 0 + p146m e n 1 := by
  have h := congrArg (PowerSeries.coeff n) (p146_dpsi0 e hode)
  rw [PowerSeries.coeff_derivative, map_add] at h
  unfold p146m
  rw [Nat.factorial_succ]
  push_cast
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
  linear_combination (n.factorial : ℚ) * h

theorem p146_rec (hode : 2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2) (n k : ℕ) :
    p146m e (n + 1) (k + 1) = p146m e n k + ((k : ℚ) + 2) * p146m e n (k + 1) +
      ((k : ℚ) + 2) * ((k : ℚ) + 3) / 2 * p146m e n (k + 2) := by
  have h := congrArg (PowerSeries.coeff n) (p146_dpsi e hode k)
  simp only [p146_coeff_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at h
  unfold p146m
  rw [Nat.factorial_succ n, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  linear_combination ((k : ℚ) + 2) * h

noncomputable def p146H : PowerSeries ℚ :=
  PowerSeries.mk fun n => e (n + 1) / ((n + 1).factorial : ℚ)

theorem p146_G (h0 : e 0 = 1) : p146u e - 1 = PowerSeries.X * p146H e := by
  ext n
  rcases n with _ | n
  · simp [p146u, h0]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp [p146u, p146H]

theorem p146_psi_X (h0 : e 0 = 1) (k : ℕ) :
    p146psi e k = PowerSeries.X ^ k * (p146f e * p146H e ^ k) := by
  unfold p146psi
  rw [p146_G e h0, mul_pow]
  ring

theorem p146_m_zero (h0 : e 0 = 1) (n k : ℕ) (h : n < k) : p146m e n k = 0 := by
  unfold p146m
  rw [p146_psi_X e h0, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  simp

theorem p146_m_diag (h0 : e 0 = 1) (h1 : e 1 = 1) (k : ℕ) : p146m e k k = 1 := by
  unfold p146m
  rw [p146_psi_X e h0, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
  have hf : PowerSeries.constantCoeff (p146f e) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p146f, PowerSeries.coeff_derivative]
    simp [p146u, h1]
  have hH : PowerSeries.constantCoeff (p146H e) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [p146H, h1]
  rw [hf, hH]
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem p146_m_col0 (n : ℕ) : p146m e n 0 = e (n + 1) := by
  unfold p146m p146psi p146f
  rw [pow_zero, mul_one, PowerSeries.coeff_derivative]
  simp only [p146u, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  have hk : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

noncomputable def p146D : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => PowerSeries.mk fun n => p146m e (n + k) k

theorem p146_D_const (h0 : e 0 = 1) (h1 : e 1 = 1) (k : ℕ) :
    PowerSeries.constantCoeff (p146D e k) = 1 := by
  cases k with
  | zero => simp [p146D]
  | succ k =>
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [p146D, PowerSeries.coeff_mk, zero_add]
    exact p146_m_diag e h0 h1 k

theorem p146_D_rel (h0 : e 0 = 1) (h1 : e 1 = 1)
    (hode : 2 * PowerSeries.derivative ℚ (p146u e) = 1 + p146u e ^ 2) (k : ℕ) :
    p146D e (k + 1) * (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) =
      p146D e k + PowerSeries.C (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * PowerSeries.X ^ 2 *
        p146D e (k + 2) := by
  have e1 : p146D e (k + 1) * (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) =
      p146D e (k + 1) - PowerSeries.C ((k : ℚ) + 1) * (PowerSeries.X * p146D e (k + 1)) := by ring
  have e2 : PowerSeries.C (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * PowerSeries.X ^ 2 * p146D e (k + 2) =
      PowerSeries.C (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) *
        (PowerSeries.X * (PowerSeries.X * p146D e (k + 2))) := by ring
  rw [e1, e2]
  ext n
  simp only [p146_coeff_add, p146_coeff_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp only [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, add_zero]
    cases k with
    | zero => simp [p146D, p146_m_diag e h0 h1]
    | succ k => simp [p146D, p146_m_diag e h0 h1]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
    cases k with
    | zero =>
      simp only [p146D, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      have := p146_rec0 e hode 0
      rw [p146_m_diag e h0 h1, p146_m_zero e h0 0 1 (by omega)] at this
      have h00 := p146_m_diag e h0 h1 0
      ring_nf at this h00 ⊢
      rw [this, h00]
      norm_num
    | succ k =>
      simp only [p146D, PowerSeries.coeff_mk]
      have := p146_rec e hode (k + 1) k
      rw [p146_m_zero e h0 (k + 1) (k + 2) (by omega)] at this
      have hd := p146_m_diag e h0 h1 k
      have hd1 := p146_m_diag e h0 h1 (k + 1)
      push_cast
      ring_nf at this hd hd1 ⊢
      linear_combination this
  · simp only [PowerSeries.coeff_succ_X_mul]
    cases k with
    | zero =>
      simp only [p146D, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      have := p146_rec0 e hode (n + 1)
      push_cast
      ring_nf at this ⊢
      linear_combination this
    | succ k =>
      simp only [p146D, PowerSeries.coeff_mk]
      have := p146_rec e hode (n + 2 + k) k
      push_cast
      ring_nf at this ⊢
      linear_combination this

end


noncomputable def p146e (n : ℕ) : ℚ := (p146U n : ℚ)

theorem p146_e0 : p146e 0 = 1 := by
  unfold p146e; rw [p146_U_small 0 (by omega)]; norm_num

theorem p146_e1 : p146e 1 = 1 := by
  unfold p146e; rw [p146_U_small 1 le_rfl]; norm_num

theorem p146_eA (n : ℕ) (hn : 1 ≤ n) :
    2 * p146e (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (p146e i * p146e (n - i)) := by
  unfold p146e
  exact_mod_cast p146_andre n hn

theorem p146_hode :
    2 * PowerSeries.derivative ℚ (p146u p146e) = 1 + p146u p146e ^ 2 :=
  p146_ode p146e p146_e0 p146_e1 p146_eA

noncomputable def p146T (k : ℕ) : PowerSeries ℚ :=
  (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) * p146D p146e (k + 1) * (p146D p146e k)⁻¹

theorem p146_inv (k : ℕ) : p146D p146e k * (p146D p146e k)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [p146_D_const p146e p146_e0 p146_e1 k]; exact one_ne_zero)

theorem p146_rel (k : ℕ) :
    (p146T k - 1) * denominator p146T k = -(numerator k * p146T (k + 1)) := by
  have ha := p146_inv k
  have hb := p146_inv (k + 1)
  have H := p146_D_rel p146e p146_e0 p146_e1 p146_hode k
  have h2 := p146_half
  rw [show ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2 = (1 / 2) * (((k : ℚ) + 1) * ((k : ℚ) + 2)) by ring,
    map_mul, map_mul] at H
  unfold denominator numerator p146T
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [ show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 by ring, show k + 1 + 1 = k + 2 from rfl]
  linear_combination
    (PowerSeries.X ^ 2 * PowerSeries.C ((k : ℚ) + 1) * PowerSeries.C ((k : ℚ) + 2) *
      (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) *
      (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 2)) * p146D p146e (k + 2) *
      (p146D p146e k)⁻¹) * hb -
    (PowerSeries.X ^ 2 * PowerSeries.C ((k : ℚ) + 1) * PowerSeries.C ((k : ℚ) + 2) *
      (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) *
      (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 2)) * p146D p146e (k + 2) *
      (p146D p146e k)⁻¹) * h2 -
    (2 * (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) *
      (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 2))) * ha -
    (2 * (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) *
      (1 - PowerSeries.X * PowerSeries.C ((k : ℚ) + 2)) * (p146D p146e k)⁻¹) * H

theorem p146_gen_eq : generating + 1 = 2 * p146D p146e 1 := by
  ext n
  rw [p146_coeff_add, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  simp only [generating, p146D, PowerSeries.coeff_mk, add_zero, p146_m_col0, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp only [count, if_pos le_rfl]
    norm_num
    exact p146_e1
  · rw [p146_count_succ (n + 1) (by omega), if_neg (by omega)]
    unfold p146e
    push_cast
    ring

theorem p146_gen : (generating + 1) * (1 - PowerSeries.X) = 2 * p146T 0 := by
  have h1 : (p146D p146e 0)⁻¹ = 1 := by
    have := p146_inv 0
    rw [show p146D p146e 0 = 1 from rfl, one_mul] at this
    rw [show p146D p146e 0 = 1 from rfl, this]
  unfold p146T
  rw [h1, p146_gen_eq]
  simp only [Nat.cast_zero, zero_add, map_one, mul_one]
  ring

end A001250Corrected

open OMA.S_oeis_a001250 A001250Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a001250.main := by
  exact ⟨p146T, p146_rel, p146_gen⟩
