import OMAStatements.S_oeis_a381658

import Mathlib

/-!
# OEIS A381658 with one progression per value: the positions of 1 are A092482

Let a be lexicographically earliest. For n ≥ 1 the competitor `p333_comp a n` copies a before n, has the value 1
at n and afterwards takes pairwise distinct values larger than everything before (the sum of a over [0, n) plus
i + 1). Every progression of equal terms of the competitor lies in positions ≤ n (`p333_comp_triple`), and is
either a progression of a or ends at n with two earlier terms equal to 1 (`p333_comp_back`).
If n ≤ 3, or n > 3 and there are no x < y < n with a x = a y = 1 and x + n = 2y, the competitor is valid, so
minimality and positivity give a n = 1 (`p333_one`). Conversely a 1 = a 2 = a 3 = 1 is a progression of value 1,
so for n > 3 a second one (x, y, n) is impossible. Hence the set of positions of 1 satisfies the recursion of
`IsA092482`, and strong induction gives a n = 1 ↔ n ∈ S.
-/

namespace OeisA381658Corrected
open OMA.S_oeis_a381658

/-- The competitor: it copies `a` before position `n`, has the value `1` at `n`, and afterwards
takes pairwise distinct values larger than every value before `n` (and larger than `1`). -/
def p333_comp (a : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := fun i =>
  if i < n then a i else if i = n then 1 else Finset.sum (Finset.range n) a + i + 1

theorem p333_comp_lt (a : ℕ → ℕ) (n i : ℕ) (h : i < n) : p333_comp a n i = a i := by
  unfold p333_comp
  rw [if_pos h]

theorem p333_comp_eq (a : ℕ → ℕ) (n : ℕ) : p333_comp a n n = 1 := by
  unfold p333_comp
  rw [if_neg (Nat.lt_irrefl n), if_pos rfl]

theorem p333_comp_gt (a : ℕ → ℕ) (n i : ℕ) (h : n < i) :
    p333_comp a n i = Finset.sum (Finset.range n) a + i + 1 := by
  unfold p333_comp
  rw [if_neg (by omega), if_neg (by omega)]

theorem p333_le_sum (a : ℕ → ℕ) (n i : ℕ) (h : i < n) :
    a i ≤ Finset.sum (Finset.range n) a :=
  Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_range.mpr h)

/-- Every triple of equal terms of the competitor lies inside the positions `≤ n`. -/
theorem p333_comp_triple (a : ℕ → ℕ) (n p k : ℕ) (hk : 0 < k)
    (h2 : p333_comp a n (p + k) = p333_comp a n (p + 2 * k)) : p + 2 * k ≤ n := by
  by_contra hcon
  have hlast := p333_comp_gt a n (p + 2 * k) (by omega)
  rw [hlast] at h2
  rcases Nat.lt_trichotomy (p + k) n with h | h | h
  · rw [p333_comp_lt a n (p + k) h] at h2
    have := p333_le_sum a n (p + k) h
    omega
  · have e : p333_comp a n (p + k) = 1 := by
      rw [h]
      exact p333_comp_eq a n
    rw [e] at h2
    omega
  · rw [p333_comp_gt a n (p + k) h] at h2
    omega

/-- A triple of the competitor ending before `n` is a triple of `a`; one ending at `n` gives
two earlier positions with the value `1`. -/
theorem p333_comp_back (a : ℕ → ℕ) (n p k : ℕ) (hk : 0 < k) (hle : p + 2 * k ≤ n)
    (h1 : p333_comp a n p = p333_comp a n (p + k))
    (h2 : p333_comp a n (p + k) = p333_comp a n (p + 2 * k)) :
    (p + 2 * k < n ∧ a p = a (p + k) ∧ a (p + k) = a (p + 2 * k)) ∨
      (p + 2 * k = n ∧ a p = 1 ∧ a (p + k) = 1) := by
  rw [p333_comp_lt a n p (by omega), p333_comp_lt a n (p + k) (by omega)] at h1
  rw [p333_comp_lt a n (p + k) (by omega)] at h2
  rcases Nat.lt_or_ge (p + 2 * k) n with h | h
  · left
    rw [p333_comp_lt a n (p + 2 * k) h] at h2
    exact ⟨h, h1, h2⟩
  · right
    have e : p + 2 * k = n := by omega
    have e1 : p333_comp a n (p + 2 * k) = 1 := by
      rw [e]
      exact p333_comp_eq a n
    rw [e1] at h2
    exact ⟨e, h1.trans h2, h2⟩

/-- Key lemma: if `n ≤ 3`, or no two earlier positions with the value `1` form a progression
with `n`, then the lexicographically earliest sequence has the value `1` at `n`. -/
theorem p333_one (a : ℕ → ℕ) (ha : OMA.S_oeis_a381658.Good a)
    (hlex : ∀ b : ℕ → ℕ, OMA.S_oeis_a381658.Good b → ∀ n, 1 ≤ n →
      (∀ i, 1 ≤ i → i < n → b i = a i) → a n ≤ b n)
    (n : ℕ) (hn : 1 ≤ n)
    (H : n ≤ 3 ∨ ∀ p k : ℕ, 1 ≤ p → 0 < k → p + 2 * k = n → a p = 1 → a (p + k) = 1 → False) :
    a n = 1 := by
  have hgood : OMA.S_oeis_a381658.Good (p333_comp a n) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Nat.lt_trichotomy i n with h | h | h
      · rw [p333_comp_lt a n i h]
        exact ha.1 i hi
      · rw [h, p333_comp_eq a n]
        exact Nat.one_pos
      · rw [p333_comp_gt a n i h]
        omega
    · intro p q k k' hp hq hk hk' t1 t2 t3 t4 e
      have l1 := p333_comp_triple a n p k hk t2
      have l2 := p333_comp_triple a n q k' hk' t4
      rcases H with h3 | H
      · constructor <;> omega
      · rcases p333_comp_back a n p k hk l1 t1 t2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · rcases p333_comp_back a n q k' hk' l2 t3 t4 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · rw [p333_comp_lt a n p (by omega), p333_comp_lt a n q (by omega)] at e
            exact ha.2 p q k k' hp hq hk hk' b2 b3 c2 c3 e
          · exact (H q k' hq hk' c1 c2 c3).elim
        · exact (H p k hp hk b1 b2 b3).elim
  have hle := hlex (p333_comp a n) hgood n hn (fun i _ hi => p333_comp_lt a n i hi)
  rw [p333_comp_eq a n] at hle
  have hpos := ha.1 n hn
  omega

end OeisA381658Corrected

open OMA.S_oeis_a381658 OeisA381658Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a381658.main := by
  intro a S hL hS
  obtain ⟨ha, hlex⟩ := hL
  have h1 : a 1 = 1 := p333_one a ha hlex 1 (Nat.le_refl 1) (Or.inl (by omega))
  have h2 : a 2 = 1 := p333_one a ha hlex 2 (by omega) (Or.inl (by omega))
  have h3 : a 3 = 1 := p333_one a ha hlex 3 (by omega) (Or.inl (by omega))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [hS n]
    constructor
    · intro han
      refine ⟨hn, ?_⟩
      by_cases h : n ≤ 3
      · exact Or.inl h
      · right
        rintro ⟨x, y, hx, hy, hxy, hyn, he⟩
        have hx1 : 1 ≤ x := ((hS x).1 hx).1
        have ax : a x = 1 := (ih x (by omega) hx1).2 hx
        have ay : a y = 1 := (ih y hyn (by omega)).2 hy
        have e1 : x + (y - x) = y := by omega
        have e2 : x + 2 * (y - x) = n := by omega
        have key := ha.2 x 1 (y - x) 1 hx1 (Nat.le_refl 1) (by omega) Nat.one_pos
          (by rw [e1, ax, ay]) (by rw [e1, e2, ay, han])
          (by rw [h1, h2]) (by rw [h2, h3]) (by rw [ax, h1])
        omega
    · rintro ⟨-, h | h⟩
      · exact p333_one a ha hlex n hn (Or.inl h)
      · refine p333_one a ha hlex n hn (Or.inr ?_)
        intro p k hp hk e ap apk
        exact h ⟨p, p + k, (ih p (by omega) hp).1 ap, (ih (p + k) (by omega) (by omega)).1 apk,
          by omega, by omega, by omega⟩
