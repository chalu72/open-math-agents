import OMAStatements.S_oeis_a298022

import Mathlib

/-!
# OEIS A298022: the g.f., the recurrence for n > 8 and the closed form for n > 4

Explicit description of the balls by linear inequalities (as for A298023), quasi-polynomial ball sizes of period 3,
hence a(n+3) = a(n) + 14 for n >= 5.
-/

namespace A298022Corrected
open OMA.S_oeis_a298022 PowerSeries

def p54c (n : ℕ) : ℤ := (ball n).card

theorem p54_cv0 : p54c 0 = 1 := by decide
theorem p54_cv1 : p54c 1 = 4 := by decide
theorem p54_cv2 : p54c 2 = 11 := by decide
theorem p54_cv3 : p54c 3 = 23 := by decide

theorem p54_nb (f g : Face) : f ∈ neighbors g ↔ g ∈ neighbors f := by
  cases f <;> cases g <;> simp [neighbors] <;> omega

theorem p54_succ (n : ℕ) (f : Face) : f ∈ ball (n + 1) ↔ f ∈ ball n ∨ ∃ g ∈ neighbors f, g ∈ ball n := by
  show f ∈ ball n ∪ (ball n).biUnion neighbors ↔ _
  rw [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨g, hg, hf⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, (p54_nb f g).mp hf, hg⟩
  · rintro (h | ⟨g, hg, hf⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hf, (p54_nb g f).mp hg⟩

theorem p54_succ_sq (n : ℕ) (j i : ℤ) : Face.square j i ∈ ball (n + 1) ↔
    Face.square j i ∈ ball n ∨ Face.square j (i - 1) ∈ ball n ∨ Face.square j (i + 1) ∈ ball n ∨ Face.up j i ∈ ball n ∨ Face.down (j - 1) i ∈ ball n := by
  rw [p54_succ]
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]

theorem p54_succ_up (n : ℕ) (j i : ℤ) : Face.up j i ∈ ball (n + 1) ↔
    Face.up j i ∈ ball n ∨ Face.square j i ∈ ball n ∨ Face.down j i ∈ ball n ∨ Face.down j (i - 1) ∈ ball n := by
  rw [p54_succ]
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]

theorem p54_succ_dn (n : ℕ) (j i : ℤ) : Face.down j i ∈ ball (n + 1) ↔
    Face.down j i ∈ ball n ∨ Face.square (j + 1) i ∈ ball n ∨ Face.up j i ∈ ball n ∨ Face.up j (i + 1) ∈ ball n := by
  rw [p54_succ]
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]

def p54P (n : ℕ) : Face → Prop
  | Face.square j i => (1 ≤ j ∧ 3*j-1 ≤ (n:ℤ) ∧ 2*j-1-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3*j+1) ∨ (j ≤ 0 ∧ -3*j+1 ≤ (n:ℤ) ∧ -3*j+1-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)+2*j-1)
  | Face.up j i => (1 ≤ j ∧ 3*j ≤ (n:ℤ) ∧ 2*j-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3*j) ∨ (j ≤ -1 ∧ -3*j ≤ (n:ℤ) ∧ -3*j-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)+2*j) ∨ (j = 0 ∧ (i = 0 ∨ (2 ≤ (n:ℤ) ∧ -1 ≤ i ∧ i ≤ 1) ∨ (2-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-2)))
  | Face.down j i => (1 ≤ j ∧ 3*j+1 ≤ (n:ℤ) ∧ 2*j-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3*j-1) ∨ (j ≤ -1 ∧ -3*j-1 ≤ (n:ℤ) ∧ -3*j-1-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)+2*j) ∨ (j = 0 ∧ ((1 ≤ (n:ℤ) ∧ -1 ≤ i ∧ i ≤ 0) ∨ (3 ≤ (n:ℤ) ∧ -2 ≤ i ∧ i ≤ 1) ∨ (2-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3)))

theorem p54_sq_p (n : ℕ) (j i : ℤ) (h : 1 ≤ j) : p54P n (Face.square j i) ↔ (3*j-1 ≤ (n:ℤ) ∧ 2*j-1-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3*j+1) := by
  simp only [p54P]
  omega

theorem p54_sq_n (n : ℕ) (j i : ℤ) (h : j ≤ 0) : p54P n (Face.square j i) ↔ (-3*j+1 ≤ (n:ℤ) ∧ -3*j+1-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)+2*j-1) := by
  simp only [p54P]
  omega

theorem p54_up_p (n : ℕ) (j i : ℤ) (h : 1 ≤ j) : p54P n (Face.up j i) ↔ (3*j ≤ (n:ℤ) ∧ 2*j-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3*j) := by
  simp only [p54P]
  omega

theorem p54_up_n (n : ℕ) (j i : ℤ) (h : j ≤ -1) : p54P n (Face.up j i) ↔ (-3*j ≤ (n:ℤ) ∧ -3*j-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)+2*j) := by
  simp only [p54P]
  omega

theorem p54_up_z (n : ℕ) (j i : ℤ) (h : j = 0) : p54P n (Face.up j i) ↔ (i = 0 ∨ (2 ≤ (n:ℤ) ∧ -1 ≤ i ∧ i ≤ 1) ∨ (2-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-2)) := by
  simp only [p54P]
  omega

theorem p54_dn_p (n : ℕ) (j i : ℤ) (h : 1 ≤ j) : p54P n (Face.down j i) ↔ (3*j+1 ≤ (n:ℤ) ∧ 2*j-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3*j-1) := by
  simp only [p54P]
  omega

theorem p54_dn_n (n : ℕ) (j i : ℤ) (h : j ≤ -1) : p54P n (Face.down j i) ↔ (-3*j-1 ≤ (n:ℤ) ∧ -3*j-1-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)+2*j) := by
  simp only [p54P]
  omega

theorem p54_dn_z (n : ℕ) (j i : ℤ) (h : j = 0) : p54P n (Face.down j i) ↔ ((1 ≤ (n:ℤ) ∧ -1 ≤ i ∧ i ≤ 0) ∨ (3 ≤ (n:ℤ) ∧ -2 ≤ i ∧ i ≤ 1) ∨ (2-(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)-3)) := by
  simp only [p54P]
  omega

theorem p54_step_sq (n : ℕ) (j i : ℤ) : p54P (n + 1) (Face.square j i) ↔
    p54P n (Face.square j i) ∨ p54P n (Face.square j (i - 1)) ∨ p54P n (Face.square j (i + 1)) ∨ p54P n (Face.up j i) ∨ p54P n (Face.down (j - 1) i) := by
  rcases (show j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with h | h | h | h
  · rw [p54_sq_n (n + 1) j i (by omega),
      p54_sq_n n j i (by omega),
      p54_sq_n n j (i - 1) (by omega),
      p54_sq_n n j (i + 1) (by omega),
      p54_up_n n j i (by omega),
      p54_dn_n n (j - 1) i (by omega)]
    omega
  · rw [p54_sq_n (n + 1) j i (by omega),
      p54_sq_n n j i (by omega),
      p54_sq_n n j (i - 1) (by omega),
      p54_sq_n n j (i + 1) (by omega),
      p54_up_z n j i (by omega),
      p54_dn_n n (j - 1) i (by omega)]
    omega
  · rw [p54_sq_p (n + 1) j i (by omega),
      p54_sq_p n j i (by omega),
      p54_sq_p n j (i - 1) (by omega),
      p54_sq_p n j (i + 1) (by omega),
      p54_up_p n j i (by omega),
      p54_dn_z n (j - 1) i (by omega)]
    omega
  · rw [p54_sq_p (n + 1) j i (by omega),
      p54_sq_p n j i (by omega),
      p54_sq_p n j (i - 1) (by omega),
      p54_sq_p n j (i + 1) (by omega),
      p54_up_p n j i (by omega),
      p54_dn_p n (j - 1) i (by omega)]
    omega

theorem p54_step_up (n : ℕ) (j i : ℤ) : p54P (n + 1) (Face.up j i) ↔
    p54P n (Face.up j i) ∨ p54P n (Face.square j i) ∨ p54P n (Face.down j i) ∨ p54P n (Face.down j (i - 1)) := by
  rcases (show j ≤ -1 ∨ j = 0 ∨ 1 ≤ j by omega) with h | h | h
  · rw [p54_up_n (n + 1) j i (by omega),
      p54_up_n n j i (by omega),
      p54_sq_n n j i (by omega),
      p54_dn_n n j i (by omega),
      p54_dn_n n j (i - 1) (by omega)]
    omega
  · rw [p54_up_z (n + 1) j i (by omega),
      p54_up_z n j i (by omega),
      p54_sq_n n j i (by omega),
      p54_dn_z n j i (by omega),
      p54_dn_z n j (i - 1) (by omega)]
    omega
  · rw [p54_up_p (n + 1) j i (by omega),
      p54_up_p n j i (by omega),
      p54_sq_p n j i (by omega),
      p54_dn_p n j i (by omega),
      p54_dn_p n j (i - 1) (by omega)]
    omega

theorem p54_step_dn (n : ℕ) (j i : ℤ) : p54P (n + 1) (Face.down j i) ↔
    p54P n (Face.down j i) ∨ p54P n (Face.square (j + 1) i) ∨ p54P n (Face.up j i) ∨ p54P n (Face.up j (i + 1)) := by
  rcases (show j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ 1 ≤ j by omega) with h | h | h | h
  · rw [p54_dn_n (n + 1) j i (by omega),
      p54_dn_n n j i (by omega),
      p54_sq_n n (j + 1) i (by omega),
      p54_up_n n j i (by omega),
      p54_up_n n j (i + 1) (by omega)]
    omega
  · rw [p54_dn_n (n + 1) j i (by omega),
      p54_dn_n n j i (by omega),
      p54_sq_n n (j + 1) i (by omega),
      p54_up_n n j i (by omega),
      p54_up_n n j (i + 1) (by omega)]
    omega
  · rw [p54_dn_z (n + 1) j i (by omega),
      p54_dn_z n j i (by omega),
      p54_sq_p n (j + 1) i (by omega),
      p54_up_z n j i (by omega),
      p54_up_z n j (i + 1) (by omega)]
    omega
  · rw [p54_dn_p (n + 1) j i (by omega),
      p54_dn_p n j i (by omega),
      p54_sq_p n (j + 1) i (by omega),
      p54_up_p n j i (by omega),
      p54_up_p n j (i + 1) (by omega)]
    omega

theorem p54_mem (n : ℕ) : ∀ f, f ∈ ball n ↔ p54P n f := by
  induction n with
  | zero =>
    intro f
    show f ∈ ({Face.up 0 0} : Finset Face) ↔ _
    rw [Finset.mem_singleton]
    cases f <;> simp only [p54P, Face.up.injEq, reduceCtorEq, false_iff] <;> omega
  | succ n ih =>
    intro f
    cases f with
    | square j i => rw [p54_succ_sq]; simp only [ih]; exact (p54_step_sq n j i).symm
    | up j i => rw [p54_succ_up]; simp only [ih]; exact (p54_step_up n j i).symm
    | down j i => rw [p54_succ_dn]; simp only [ih]; exact (p54_step_dn n j i).symm

noncomputable def p54seg (c : ℤ → ℤ → Face) (K : ℕ) (a0 a1 b0 b1 : ℤ) : Finset Face :=
  (Finset.Icc (1:ℤ) (K:ℤ)).biUnion (fun j => (Finset.Icc (a0 + a1 * j) (b0 + b1 * j)).image (c j))

theorem p54_mem_seg (c : ℤ → ℤ → Face) (K : ℕ) (a0 a1 b0 b1 : ℤ) (f : Face) :
    f ∈ p54seg c K a0 a1 b0 b1 ↔
      ∃ j i : ℤ, 1 ≤ j ∧ j ≤ (K:ℤ) ∧ a0 + a1 * j ≤ i ∧ i ≤ b0 + b1 * j ∧ c j i = f := by
  unfold p54seg
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, i, ⟨h3, h4⟩, h5⟩
    exact ⟨j, i, h1, h2, h3, h4, h5⟩
  · rintro ⟨j, i, h1, h2, h3, h4, h5⟩
    exact ⟨j, ⟨h1, h2⟩, i, ⟨h3, h4⟩, h5⟩

theorem p54_sum_lin (c0 c1 : ℤ) (K : ℕ) :
    2 * ∑ j ∈ Finset.Icc (1:ℤ) (K:ℤ), (c0 + c1 * j) = 2 * (K:ℤ) * c0 + c1 * (K:ℤ) * ((K:ℤ) + 1) := by
  induction K with
  | zero =>
    rw [show Finset.Icc (1:ℤ) ((0:ℕ):ℤ) = ∅ from Finset.Icc_eq_empty (by norm_num)]
    simp
  | succ K ih =>
    have h : Finset.Icc (1:ℤ) ((K + 1 : ℕ) : ℤ) = insert ((K:ℤ) + 1) (Finset.Icc (1:ℤ) (K:ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [h, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), mul_add, ih]
    push_cast
    ring

theorem p54_seg_card (c : ℤ → ℤ → Face) (hc : ∀ j i j' i' : ℤ, c j i = c j' i' → j = j' ∧ i = i')
    (K : ℕ) (a0 a1 b0 b1 : ℤ) (hlen : ∀ j : ℤ, 1 ≤ j → j ≤ (K:ℤ) → a0 + a1 * j ≤ b0 + b1 * j + 1) :
    2 * ((p54seg c K a0 a1 b0 b1).card : ℤ) = 2 * (K:ℤ) * (b0 + 1 - a0) + (b1 - a1) * (K:ℤ) * ((K:ℤ) + 1) := by
  unfold p54seg
  rw [Finset.card_biUnion]
  · rw [← p54_sum_lin, Nat.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hl := hlen j hj.1 hj.2
    rw [Finset.card_image_of_injective _ (fun i i' h => (hc j i j i' h).2), Int.card_Icc,
      Int.toNat_of_nonneg (by linarith)]
    ring
  · intro j hj j' hj' hne
    refine Finset.disjoint_left.mpr ?_
    intro f h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
    obtain ⟨i', _, he⟩ := h2
    exact hne (hc j' i' j i he).1.symm

theorem p54_seg_disj (c c' : ℤ → ℤ → Face) (K K' : ℕ) (a0 a1 b0 b1 a0' a1' b0' b1' : ℤ)
    (h : ∀ j i j' i' : ℤ, 1 ≤ j → j ≤ (K:ℤ) → 1 ≤ j' → j' ≤ (K':ℤ) → c j i = c' j' i' → False) :
    Disjoint (p54seg c K a0 a1 b0 b1) (p54seg c' K' a0' a1' b0' b1') := by
  rw [Finset.disjoint_left]
  intro f h1 h2
  rw [p54_mem_seg] at h1 h2
  obtain ⟨j, i, e1, e2, _, _, rfl⟩ := h1
  obtain ⟨j', i', e3, e4, _, _, he⟩ := h2
  exact h j i j' i' e1 e2 e3 e4 he.symm

def p54cSn (k i : ℤ) : Face := Face.square (1 - k) i
def p54cUn (k i : ℤ) : Face := Face.up (-k) i
def p54cUz (k i : ℤ) : Face := Face.up (k - 1) i
def p54cDn (k i : ℤ) : Face := Face.down (-k) i
def p54cDz (k i : ℤ) : Face := Face.down (k - 1) i

theorem p54_ball_eq (n KA KB KC KD : ℕ) (hn : 4 ≤ n) (hA : KA = (n + 1) / 3) (hB : KB = (n + 2) / 3) (hC : KC = n / 3) (hD : KD + 1 = KB) :
    ball n = (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) ∪
      ((p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) ∪
      ((p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) ∪
      ((p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) ∪
      ((p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) ∪
      ((p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) ∪
      ((p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) ∪
      ((p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0)))))))) := by
  ext f
  rw [p54_mem]
  simp only [Finset.mem_union, p54_mem_seg]
  cases f with
  | square j i =>
    simp only [p54P]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨j, i, by omega, by omega, by omega, by omega, rfl⟩
      · exact Or.inr (Or.inl ⟨(1 - j), i, by omega, by omega, by omega, by omega, by show Face.square (1 - (1 - j)) i = Face.square j i; rw [show (1:ℤ) - (1 - j) = j by omega]⟩)
    · rintro (⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩) <;>
        simp only [p54cSn, p54cUn, p54cUz, p54cDn, p54cDz, Face.square.injEq, reduceCtorEq] at he <;> omega
  | up j i =>
    simp only [p54P]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inr (Or.inl ⟨j, i, by omega, by omega, by omega, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(-j), i, by omega, by omega, by omega, by omega, by show Face.up (-(-j)) i = Face.up j i; rw [show -(-j) = j by omega]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j + 1), i, by omega, by omega, by omega, by omega, by show Face.up (j + 1 - 1) i = Face.up j i; rw [show j + 1 - 1 = j by omega]⟩))))
    · rintro (⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩) <;>
        simp only [p54cSn, p54cUn, p54cUz, p54cDn, p54cDz, Face.up.injEq, reduceCtorEq] at he <;> omega
  | down j i =>
    simp only [p54P]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, by omega, by omega, by omega, by omega, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(-j), i, by omega, by omega, by omega, by omega, by show Face.down (-(-j)) i = Face.down j i; rw [show -(-j) = j by omega]⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(j + 1), i, by omega, by omega, by omega, by omega, by show Face.down (j + 1 - 1) i = Face.down j i; rw [show j + 1 - 1 = j by omega]⟩)))))))
    · rintro (⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩ | ⟨j', i', h1, h2, h3, h4, he⟩) <;>
        simp only [p54cSn, p54cUn, p54cUz, p54cDn, p54cDz, Face.down.injEq, reduceCtorEq] at he <;> omega

theorem p54_card (n KA KB KC KD : ℕ) (hn : 4 ≤ n) (hA : KA = (n + 1) / 3) (hB : KB = (n + 2) / 3) (hC : KC = n / 3) (hD : KD + 1 = KB) :
    2 * p54c n = (2 * ((KA:ℕ):ℤ) * (((n:ℤ) + 1) + 1 - (-1 - (n:ℤ))) + ((-3) - 2) * ((KA:ℕ):ℤ) * (((KA:ℕ):ℤ) + 1)) +
      (2 * ((KB:ℕ):ℤ) * (((n:ℤ) + 1) + 1 - (-2 - (n:ℤ))) + ((-2) - 3) * ((KB:ℕ):ℤ) * (((KB:ℕ):ℤ) + 1)) +
      (2 * ((KC:ℕ):ℤ) * ((n:ℤ) + 1 - (-(n:ℤ))) + ((-3) - 2) * ((KC:ℕ):ℤ) * (((KC:ℕ):ℤ) + 1)) +
      (2 * ((KC:ℕ):ℤ) * ((n:ℤ) + 1 - (-(n:ℤ))) + ((-2) - 3) * ((KC:ℕ):ℤ) * (((KC:ℕ):ℤ) + 1)) +
      (2 * ((1:ℕ):ℤ) * (((n:ℤ) - 2) + 1 - (2 - (n:ℤ))) + (0 - 0) * ((1:ℕ):ℤ) * (((1:ℕ):ℤ) + 1)) +
      (2 * ((KD:ℕ):ℤ) * (((n:ℤ) - 1) + 1 - (-(n:ℤ))) + ((-3) - 2) * ((KD:ℕ):ℤ) * (((KD:ℕ):ℤ) + 1)) +
      (2 * ((KA:ℕ):ℤ) * ((n:ℤ) + 1 - (-1 - (n:ℤ))) + ((-2) - 3) * ((KA:ℕ):ℤ) * (((KA:ℕ):ℤ) + 1)) +
      (2 * ((1:ℕ):ℤ) * (((n:ℤ) - 3) + 1 - (2 - (n:ℤ))) + (0 - 0) * ((1:ℕ):ℤ) * (((1:ℕ):ℤ) + 1)) := by
  have e := p54_ball_eq n KA KB KC KD hn hA hB hC hD
  have c1 := p54_seg_card Face.square (by intro j i j' i' h; simp only [Face.square.injEq] at h; omega) KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)
    (by intro j h1 h2; omega)
  have c2 := p54_seg_card p54cSn (by intro j i j' i' h; simp only [p54cSn, Face.square.injEq] at h; omega) KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)
    (by intro j h1 h2; omega)
  have c3 := p54_seg_card Face.up (by intro j i j' i' h; simp only [Face.up.injEq] at h; omega) KC (-(n:ℤ)) 2 (n:ℤ) (-3)
    (by intro j h1 h2; omega)
  have c4 := p54_seg_card p54cUn (by intro j i j' i' h; simp only [p54cUn, Face.up.injEq] at h; omega) KC (-(n:ℤ)) 3 (n:ℤ) (-2)
    (by intro j h1 h2; omega)
  have c5 := p54_seg_card p54cUz (by intro j i j' i' h; simp only [p54cUz, Face.up.injEq] at h; omega) 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0
    (by intro j h1 h2; omega)
  have c6 := p54_seg_card Face.down (by intro j i j' i' h; simp only [Face.down.injEq] at h; omega) KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)
    (by intro j h1 h2; omega)
  have c7 := p54_seg_card p54cDn (by intro j i j' i' h; simp only [p54cDn, Face.down.injEq] at h; omega) KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)
    (by intro j h1 h2; omega)
  have c8 := p54_seg_card p54cDz (by intro j i j' i' h; simp only [p54cDz, Face.down.injEq] at h; omega) 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0
    (by intro j h1 h2; omega)
  have d12 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, Face.square.injEq] at he; omega)
  have d13 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [reduceCtorEq] at he)
  have d14 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUn, reduceCtorEq] at he)
  have d15 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUz, reduceCtorEq] at he)
  have d16 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [reduceCtorEq] at he)
  have d17 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDn, reduceCtorEq] at he)
  have d18 : Disjoint (p54seg Face.square KA (-1 - (n:ℤ)) 2 ((n:ℤ) + 1) (-3)) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDz, reduceCtorEq] at he)
  have d23 : Disjoint (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, reduceCtorEq] at he)
  have d24 : Disjoint (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, p54cUn, reduceCtorEq] at he)
  have d25 : Disjoint (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, p54cUz, reduceCtorEq] at he)
  have d26 : Disjoint (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, reduceCtorEq] at he)
  have d27 : Disjoint (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, p54cDn, reduceCtorEq] at he)
  have d28 : Disjoint (p54seg p54cSn KB (-2 - (n:ℤ)) 3 ((n:ℤ) + 1) (-2)) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cSn, p54cDz, reduceCtorEq] at he)
  have d34 : Disjoint (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUn, Face.up.injEq] at he; omega)
  have d35 : Disjoint (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUz, Face.up.injEq] at he; omega)
  have d36 : Disjoint (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [reduceCtorEq] at he)
  have d37 : Disjoint (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDn, reduceCtorEq] at he)
  have d38 : Disjoint (p54seg Face.up KC (-(n:ℤ)) 2 (n:ℤ) (-3)) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDz, reduceCtorEq] at he)
  have d45 : Disjoint (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUn, p54cUz, Face.up.injEq] at he; omega)
  have d46 : Disjoint (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUn, reduceCtorEq] at he)
  have d47 : Disjoint (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUn, p54cDn, reduceCtorEq] at he)
  have d48 : Disjoint (p54seg p54cUn KC (-(n:ℤ)) 3 (n:ℤ) (-2)) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUn, p54cDz, reduceCtorEq] at he)
  have d56 : Disjoint (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUz, reduceCtorEq] at he)
  have d57 : Disjoint (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUz, p54cDn, reduceCtorEq] at he)
  have d58 : Disjoint (p54seg p54cUz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 2) 0) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cUz, p54cDz, reduceCtorEq] at he)
  have d67 : Disjoint (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDn, Face.down.injEq] at he; omega)
  have d68 : Disjoint (p54seg Face.down KD (-(n:ℤ)) 2 ((n:ℤ) - 1) (-3)) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDz, Face.down.injEq] at he; omega)
  have d78 : Disjoint (p54seg p54cDn KA (-1 - (n:ℤ)) 3 (n:ℤ) (-2)) (p54seg p54cDz 1 (2 - (n:ℤ)) 0 ((n:ℤ) - 3) 0) :=
    p54_seg_disj _ _ _ _ _ _ _ _ _ _ _ _ (by intro j i j' i' h1 h2 h3 h4 he; simp only [p54cDn, p54cDz, Face.down.injEq] at he; omega)
  unfold p54c
  rw [e, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d12, Finset.disjoint_union_right.mpr ⟨d13, Finset.disjoint_union_right.mpr ⟨d14, Finset.disjoint_union_right.mpr ⟨d15, Finset.disjoint_union_right.mpr ⟨d16, Finset.disjoint_union_right.mpr ⟨d17, d18⟩⟩⟩⟩⟩⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d23, Finset.disjoint_union_right.mpr ⟨d24, Finset.disjoint_union_right.mpr ⟨d25, Finset.disjoint_union_right.mpr ⟨d26, Finset.disjoint_union_right.mpr ⟨d27, d28⟩⟩⟩⟩⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d34, Finset.disjoint_union_right.mpr ⟨d35, Finset.disjoint_union_right.mpr ⟨d36, Finset.disjoint_union_right.mpr ⟨d37, d38⟩⟩⟩⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d45, Finset.disjoint_union_right.mpr ⟨d46, Finset.disjoint_union_right.mpr ⟨d47, d48⟩⟩⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d56, Finset.disjoint_union_right.mpr ⟨d57, d58⟩⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d67, d68⟩),
    Finset.card_union_of_disjoint (d78)]
  push_cast at c5 c8 ⊢
  linear_combination c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8

theorem p54_cf0 (m : ℕ) : p54c (3 * m + 4) = 21 * (m:ℤ) ^ 2 + 63 * (m:ℤ) + 40 := by
  have h := p54_card (3 * m + 4) (m + 1) (m + 2) (m + 1) (m + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  push_cast at h
  linarith

theorem p54_cf1 (m : ℕ) : p54c (3 * m + 5) = 21 * (m:ℤ) ^ 2 + 77 * (m:ℤ) + 63 := by
  have h := p54_card (3 * m + 5) (m + 2) (m + 2) (m + 1) (m + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  push_cast at h
  linarith

theorem p54_cf2 (m : ℕ) : p54c (3 * m + 6) = 21 * (m:ℤ) ^ 2 + 91 * (m:ℤ) + 91 := by
  have h := p54_card (3 * m + 6) (m + 2) (m + 2) (m + 2) (m + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  push_cast at h
  linarith

theorem p54_cv4 : p54c 4 = 40 := by have h := p54_cf0 0; simpa using h
theorem p54_cv5 : p54c 5 = 63 := by have h := p54_cf1 0; simpa using h
theorem p54_cv6 : p54c 6 = 91 := by have h := p54_cf2 0; simpa using h
theorem p54_cv7 : p54c 7 = 124 := by have h := p54_cf0 1; simpa using h
theorem p54_cv8 : p54c 8 = 161 := by have h := p54_cf1 1; simpa using h

theorem p54_a_succ (n : ℕ) : a (n + 1) = p54c (n + 1) - p54c n := rfl

theorem p54_v0 : a 0 = 1 := rfl

theorem p54_v1 : a 1 = 3 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, p54_a_succ, p54_cv1, p54_cv0]
  norm_num

theorem p54_v2 : a 2 = 7 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, p54_a_succ, p54_cv2, p54_cv1]
  norm_num

theorem p54_v3 : a 3 = 12 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, p54_a_succ, p54_cv3, p54_cv2]
  norm_num

theorem p54_v4 : a 4 = 17 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, p54_a_succ, p54_cv4, p54_cv3]
  norm_num

theorem p54_v5 : a 5 = 23 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, p54_a_succ, p54_cv5, p54_cv4]
  norm_num

theorem p54_v6 : a 6 = 28 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, p54_a_succ, p54_cv6, p54_cv5]
  norm_num

theorem p54_v7 : a 7 = 33 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, p54_a_succ, p54_cv7, p54_cv6]
  norm_num

theorem p54_v8 : a 8 = 37 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, p54_a_succ, p54_cv8, p54_cv7]
  norm_num

theorem p54_A2 (k : ℕ) : a (3 * k + 5) = 14 * (k : ℤ) + 23 := by
  have h : a (3 * k + 5) = p54c (3 * k + 5) - p54c (3 * k + 4) := p54_a_succ (3 * k + 4)
  rw [h, p54_cf1, p54_cf0]
  ring

theorem p54_A0 (k : ℕ) : a (3 * k + 6) = 14 * (k : ℤ) + 28 := by
  have h : a (3 * k + 6) = p54c (3 * k + 6) - p54c (3 * k + 5) := p54_a_succ (3 * k + 5)
  rw [h, p54_cf2, p54_cf1]
  ring

theorem p54_A1 (k : ℕ) : a (3 * k + 7) = 14 * (k : ℤ) + 33 := by
  have h : a (3 * k + 7) = p54c (3 * k + 7) - p54c (3 * k + 6) := p54_a_succ (3 * k + 6)
  have h2 : p54c (3 * k + 7) = 21 * ((k + 1 : ℕ) : ℤ) ^ 2 + 63 * ((k + 1 : ℕ) : ℤ) + 40 := by
    rw [show 3 * k + 7 = 3 * (k + 1) + 4 by omega]
    exact p54_cf0 (k + 1)
  rw [h, h2, p54_cf2]
  push_cast
  ring

theorem p54_a3 (n : ℕ) (hn : 5 ≤ n) : a (n + 3) = a n + 14 := by
  obtain ⟨k, h | h | h⟩ : ∃ k, n = 3 * k + 5 ∨ n = 3 * k + 6 ∨ n = 3 * k + 7 := ⟨(n - 5) / 3, by omega⟩
  · subst h
    rw [show 3 * k + 5 + 3 = 3 * (k + 1) + 5 by omega, p54_A2 (k + 1), p54_A2 k]
    push_cast
    ring
  · subst h
    rw [show 3 * k + 6 + 3 = 3 * (k + 1) + 6 by omega, p54_A0 (k + 1), p54_A0 k]
    push_cast
    ring
  · subst h
    rw [show 3 * k + 7 + 3 = 3 * (k + 1) + 7 by omega, p54_A1 (k + 1), p54_A1 k]
    push_cast
    ring

theorem p54_rec (k : ℕ) : a (k + 9) = a (k + 8) + a (k + 6) - a (k + 5) := by
  have h1 : a (k + 9) = a (k + 6) + 14 := p54_a3 (k + 6) (by omega)
  have h2 : a (k + 8) = a (k + 5) + 14 := p54_a3 (k + 5) (by omega)
  rw [h1, h2]
  ring

theorem p54_p3a (k : ℕ) : periodThree (3 * k + 5 + 2) = -1 := by
  have h : (3 * k + 5 + 2) % 3 = 1 := by omega
  simp only [periodThree, h]

theorem p54_p3b (k : ℕ) : periodThree (3 * k + 6 + 2) = 0 := by
  have h : (3 * k + 6 + 2) % 3 = 2 := by omega
  simp only [periodThree, h]

theorem p54_p3c (k : ℕ) : periodThree (3 * k + 7 + 2) = 1 := by
  have h : (3 * k + 7 + 2) % 3 = 0 := by omega
  simp only [periodThree, h]

theorem p54_closed (n : ℕ) (hn : 4 < n) : 9 * a n = 42 * (n : ℤ) + 3 * periodThree (n + 2) := by
  obtain ⟨k, h | h | h⟩ : ∃ k, n = 3 * k + 5 ∨ n = 3 * k + 6 ∨ n = 3 * k + 7 := ⟨(n - 5) / 3, by omega⟩
  · subst h
    rw [p54_A2, p54_p3a]
    push_cast
    ring
  · subst h
    rw [p54_A0, p54_p3b]
    push_cast
    ring
  · subst h
    rw [p54_A1, p54_p3c]
    push_cast
    ring

end A298022Corrected

open OMA.S_oeis_a298022 A298022Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a298022.main := by
  show (PowerSeries.mk a * ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      1 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 4 +
        2 * PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 8) ∧
    (∀ n : ℕ, 8 < n → a n = a (n-1) + a (n-3) - a (n-4)) ∧
    (∀ n : ℕ, 4 < n → 9 * a n = 42 * (n : ℤ) + 3 * periodThree (n+2))
  refine ⟨?_, ?_, p54_closed⟩
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) ^ 2 * (1 + X + X ^ 2) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 3 + X ^ 4 := by
      ring
    have h2 : (1 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 8 : ℤ⟦X⟧) =
        1 + C 2 * X ^ 1 + C 4 * X ^ 2 + C 4 * X ^ 3 + C 3 * X ^ 4 + C 2 * X ^ 5 - C 2 * X ^ 8 := by
      rw [← hC 2, ← hC 4, ← hC 3]
      ring
    rw [h1, h2]
    simp only [mul_add, mul_sub, mul_one]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_one, coeff_C, coeff_mk]
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> simp [p54_v0, p54_v1, p54_v2, p54_v3, p54_v4, p54_v5, p54_v6, p54_v7, p54_v8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have hr := p54_rec m
      have e1 : m + 9 - 1 = m + 8 := by omega
      have e3 : m + 9 - 3 = m + 6 := by omega
      have e4 : m + 9 - 4 = m + 5 := by omega
      simp only [e1, e3, e4]
      simp
      linarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have e1 : k + 9 - 1 = k + 8 := by omega
    have e3 : k + 9 - 3 = k + 6 := by omega
    have e4 : k + 9 - 4 = k + 5 := by omega
    rw [e1, e3, e4]
    exact p54_rec k

