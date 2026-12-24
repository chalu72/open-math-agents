import OMAStatements.S_oeis_a299638

import Mathlib

/-!
# Kimberling's five inequalities for the system a, b, c, d = least new numbers, e = a + b + c + d,
with the corrected bound 4 for c

The proof first shows that `state n` is one step of the same system written with a set of placed numbers
(`p302_bridge`), and then proves the inequalities by the block structure of the system: after 4q steps the
placed numbers are exactly 1, ..., 17q together with the earlier values of e, and 17j + 9 ≤ e(j) ≤ 17j + 12
(`p302_inv`). Within the block of four steps 4q, ..., 4q + 3 the values a, b, c, d are read off from this
(`p302_block`), which gives the five double inequalities (`p302_ineq`); the value 4 for c occurs (first at
n = 26). The same five inequalities were proved for the encoding of oeis-a299641 on the branch
`oeis-a299641-corrected`.
-/

namespace OeisA299638Corrected
open OMA.S_oeis_a299638

noncomputable def p302_sA (S : Finset ℕ) : ℕ := leastNew S

noncomputable def p302_sB (S : Finset ℕ) : ℕ := leastNew (insert (p302_sA S) S)

noncomputable def p302_sC (S : Finset ℕ) : ℕ :=
  leastNew (insert (p302_sB S) (insert (p302_sA S) S))

noncomputable def p302_sD (S : Finset ℕ) : ℕ :=
  leastNew (insert (p302_sC S) (insert (p302_sB S) (insert (p302_sA S) S)))

noncomputable def p302_pl : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    insert (p302_sA (p302_pl n) + p302_sB (p302_pl n) + p302_sC (p302_pl n) + p302_sD (p302_pl n))
      (insert (p302_sD (p302_pl n)) (insert (p302_sC (p302_pl n)) (insert (p302_sB (p302_pl n))
        (insert (p302_sA (p302_pl n)) (p302_pl n)))))

noncomputable def p302_a (n : ℕ) : ℕ := p302_sA (p302_pl n)

noncomputable def p302_b (n : ℕ) : ℕ := p302_sB (p302_pl n)

noncomputable def p302_c (n : ℕ) : ℕ := p302_sC (p302_pl n)

noncomputable def p302_d (n : ℕ) : ℕ := p302_sD (p302_pl n)

noncomputable def p302_e (n : ℕ) : ℕ := p302_a n + p302_b n + p302_c n + p302_d n

noncomputable def p302_F (U : Finset ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ :=
  (p302_sA U, p302_sB U, p302_sC U, p302_sD U, p302_sA U + p302_sB U + p302_sC U + p302_sD U,
    insert (p302_sA U + p302_sB U + p302_sC U + p302_sD U) (insert (p302_sD U)
      (insert (p302_sC U) (insert (p302_sB U) (insert (p302_sA U) U)))))

theorem p302_leastNew_eq (S : Finset ℕ) (m : ℕ) (h0 : 0 < m) (hm : m ∉ S)
    (hlt : ∀ k, 0 < k → k < m → k ∈ S) : leastNew S = m := by
  unfold leastNew
  have hne : ({k : ℕ | 0 < k ∧ k ∉ S} : Set ℕ).Nonempty := ⟨m, h0, hm⟩
  have h1 : 0 < sInf {k : ℕ | 0 < k ∧ k ∉ S} ∧ sInf {k : ℕ | 0 < k ∧ k ∉ S} ∉ S :=
    Nat.sInf_mem hne
  have h2 : sInf {k : ℕ | 0 < k ∧ k ∉ S} ≤ m := Nat.sInf_le ⟨h0, hm⟩
  by_contra hc
  exact h1.2 (hlt _ h1.1 (by omega))

theorem p302_step4 (S : Finset ℕ) (x1 x2 x3 x4 : ℕ) (h0 : 0 < x1) (h12 : x1 < x2)
    (h23 : x2 < x3) (h34 : x3 < x4) (n1 : x1 ∉ S) (n2 : x2 ∉ S) (n3 : x3 ∉ S) (n4 : x4 ∉ S)
    (hin : ∀ k, 0 < k → k < x4 → k ≠ x1 → k ≠ x2 → k ≠ x3 → k ∈ S) :
    p302_sA S = x1 ∧ p302_sB S = x2 ∧ p302_sC S = x3 ∧ p302_sD S = x4 := by
  have hA : p302_sA S = x1 :=
    p302_leastNew_eq S x1 h0 n1
      (fun k hk1 hk2 => hin k hk1 (by omega) (by omega) (by omega) (by omega))
  have hB : p302_sB S = x2 := by
    unfold p302_sB
    rw [hA]
    apply p302_leastNew_eq _ _ (by omega)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, n2⟩
    · intro k hk1 hk2
      simp only [Finset.mem_insert]
      by_cases q1 : k = x1
      · exact Or.inl q1
      · exact Or.inr (hin k hk1 (by omega) q1 (by omega) (by omega))
  have hC : p302_sC S = x3 := by
    unfold p302_sC
    rw [hA, hB]
    apply p302_leastNew_eq _ _ (by omega)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, n3⟩
    · intro k hk1 hk2
      simp only [Finset.mem_insert]
      by_cases q2 : k = x2
      · exact Or.inl q2
      by_cases q1 : k = x1
      · exact Or.inr (Or.inl q1)
      exact Or.inr (Or.inr (hin k hk1 (by omega) q1 q2 (by omega)))
  have hD : p302_sD S = x4 := by
    unfold p302_sD
    rw [hA, hB, hC]
    apply p302_leastNew_eq _ _ (by omega)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, by omega, n4⟩
    · intro k hk1 hk2
      simp only [Finset.mem_insert]
      by_cases q3 : k = x3
      · exact Or.inl q3
      by_cases q2 : k = x2
      · exact Or.inr (Or.inl q2)
      by_cases q1 : k = x1
      · exact Or.inr (Or.inr (Or.inl q1))
      exact Or.inr (Or.inr (Or.inr (hin k hk1 hk2 q1 q2 q3)))
  exact ⟨hA, hB, hC, hD⟩

theorem p302_placed_succ (n : ℕ) : p302_pl (n + 1) =
    insert (p302_e n) (insert (p302_d n) (insert (p302_c n)
    (insert (p302_b n) (insert (p302_a n) (p302_pl n))))) := rfl

theorem p302_one_step (n L x1 x2 x3 x4 : ℕ)
    (hMem : ∀ k, k ∈ p302_pl n ↔ (1 ≤ k ∧ k ≤ L) ∨ ∃ j, j < n ∧ k = p302_e j)
    (h0 : L < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (hn : ∀ k, (k = x1 ∨ k = x2 ∨ k = x3 ∨ k = x4) → ∀ j, j < n → k ≠ p302_e j)
    (hgap : ∀ k, L < k → k < x4 → k ≠ x1 → k ≠ x2 → k ≠ x3 → ∃ j, j < n ∧ k = p302_e j) :
    p302_a n = x1 ∧ p302_b n = x2 ∧ p302_c n = x3 ∧ p302_d n = x4 ∧
      ∀ k, k ∈ p302_pl (n + 1) ↔ (1 ≤ k ∧ k ≤ x4) ∨ ∃ j, j < n + 1 ∧ k = p302_e j := by
  have hnot : ∀ k, L < k → (k = x1 ∨ k = x2 ∨ k = x3 ∨ k = x4) → k ∉ p302_pl n := by
    intro k hk hx hmem
    rcases (hMem k).1 hmem with h | ⟨j, hj, hkj⟩
    · omega
    · exact hn k hx j hj hkj
  obtain ⟨hA, hB, hC, hD⟩ := p302_step4 (p302_pl n) x1 x2 x3 x4 (by omega) h12 h23 h34
    (hnot _ (by omega) (Or.inl rfl)) (hnot _ (by omega) (Or.inr (Or.inl rfl)))
    (hnot _ (by omega) (Or.inr (Or.inr (Or.inl rfl))))
    (hnot _ (by omega) (Or.inr (Or.inr (Or.inr rfl))))
    (by
      intro k hk1 hk2 q1 q2 q3
      rw [hMem]
      by_cases hL : k ≤ L
      · exact Or.inl ⟨by omega, hL⟩
      · exact Or.inr (hgap k (by omega) hk2 q1 q2 q3))
  have ha : p302_a n = x1 := hA
  have hb : p302_b n = x2 := hB
  have hc : p302_c n = x3 := hC
  have hd : p302_d n = x4 := hD
  refine ⟨ha, hb, hc, hd, ?_⟩
  intro k
  rw [p302_placed_succ, ha, hb, hc, hd]
  simp only [Finset.mem_insert, hMem]
  constructor
  · rintro (h | h | h | h | h | ⟨h1, h2⟩ | ⟨j, hj, hkj⟩)
    · exact Or.inr ⟨n, by omega, h⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨j, by omega, hkj⟩
  · rintro (⟨h1, h2⟩ | ⟨j, hj, hkj⟩)
    · rcases Nat.lt_or_ge L k with hL | hL
      · by_cases q4 : k = x4
        · exact Or.inr (Or.inl q4)
        by_cases q3 : k = x3
        · exact Or.inr (Or.inr (Or.inl q3))
        by_cases q2 : k = x2
        · exact Or.inr (Or.inr (Or.inr (Or.inl q2)))
        by_cases q1 : k = x1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl q1))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hgap k hL (by omega) q1 q2 q3))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hL⟩)))))
    · rcases Nat.lt_or_ge j n with hj' | hj'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj', hkj⟩)))))
      · have hjn : j = n := by omega
        subst hjn
        exact Or.inl hkj

theorem p302_mid (q : ℕ)
    (hMem : ∀ k, k ∈ p302_pl (4 * q + 2) ↔ (1 ≤ k ∧ k ≤ 17 * q + 8) ∨
      ∃ j, j < 4 * q + 2 ∧ k = p302_e j)
    (hB : ∀ j, j < 4 * q + 2 → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12)
    (x1 x2 x3 : ℕ) (hx1 : 17 * q + 8 < x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hx3 : x3 ≤ 17 * q + 12) (hne : p302_e q ≠ x1 ∧ p302_e q ≠ x2 ∧ p302_e q ≠ x3) :
    p302_a (4 * q + 2) = x1 ∧ p302_b (4 * q + 2) = x2 ∧ p302_c (4 * q + 2) = x3 ∧
      p302_d (4 * q + 2) = 17 * q + 13 ∧
      ∀ k, k ∈ p302_pl (4 * q + 2 + 1) ↔ (1 ≤ k ∧ k ≤ 17 * q + 13) ∨
        ∃ j, j < 4 * q + 2 + 1 ∧ k = p302_e j := by
  have hq := hB q (by omega)
  apply p302_one_step (4 * q + 2) (17 * q + 8) x1 x2 x3 (17 * q + 13) hMem hx1 h12 h23
    (by omega)
  · intro k hk j hj hkj
    have hj2 := hB j hj
    rcases Nat.lt_trichotomy j q with hl | hl | hl
    · omega
    · subst hl
      omega
    · omega
  · intro k h1 h2 q1 q2 q3
    exact ⟨q, by omega, by omega⟩

theorem p302_block (q : ℕ)
    (hMem : ∀ k, k ∈ p302_pl (4 * q) ↔ (1 ≤ k ∧ k ≤ 17 * q) ∨ ∃ j, j < 4 * q ∧ k = p302_e j)
    (hB : ∀ j, j < 4 * q → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12) :
    (p302_a (4 * q) = 17 * q + 1 ∧ p302_b (4 * q) = 17 * q + 2 ∧ p302_c (4 * q) = 17 * q + 3 ∧
      p302_d (4 * q) = 17 * q + 4 ∧ p302_e (4 * q) = 68 * q + 10) ∧
    (p302_a (4 * q + 1) = 17 * q + 5 ∧ p302_b (4 * q + 1) = 17 * q + 6 ∧
      p302_c (4 * q + 1) = 17 * q + 7 ∧
      p302_d (4 * q + 1) = 17 * q + 8 ∧ p302_e (4 * q + 1) = 68 * q + 26) ∧
    (17 * q + 9 ≤ p302_a (4 * q + 2) ∧ p302_a (4 * q + 2) ≤ 17 * q + 10 ∧
      17 * q + 10 ≤ p302_b (4 * q + 2) ∧ p302_b (4 * q + 2) ≤ 17 * q + 11 ∧
      17 * q + 11 ≤ p302_c (4 * q + 2) ∧ p302_c (4 * q + 2) ≤ 17 * q + 12 ∧
      p302_d (4 * q + 2) = 17 * q + 13 ∧
      68 * q + 43 ≤ p302_e (4 * q + 2) ∧ p302_e (4 * q + 2) ≤ 68 * q + 46) ∧
    (p302_a (4 * q + 3) = 17 * q + 14 ∧ p302_b (4 * q + 3) = 17 * q + 15 ∧
      p302_c (4 * q + 3) = 17 * q + 16 ∧ p302_d (4 * q + 3) = 17 * q + 17 ∧
      p302_e (4 * q + 3) = 68 * q + 62) ∧
    (∀ k, k ∈ p302_pl (4 * q + 4) ↔ (1 ≤ k ∧ k ≤ 17 * q + 17) ∨
      ∃ j, j < 4 * q + 4 ∧ k = p302_e j) ∧
    (∀ j, j < 4 * q + 4 → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12) := by
  -- step 4q
  obtain ⟨a0, b0, c0, d0, M1⟩ := p302_one_step (4 * q) (17 * q) (17 * q + 1) (17 * q + 2)
    (17 * q + 3) (17 * q + 4) hMem (by omega) (by omega) (by omega) (by omega)
    (by
      intro k hk j hj hkj
      have := hB j hj
      omega)
    (by
      intro k h1 h2 q1 q2 q3
      exfalso
      omega)
  have e0 : p302_e (4 * q) = 68 * q + 10 := by
    show p302_a (4 * q) + p302_b (4 * q) + p302_c (4 * q) + p302_d (4 * q) = _
    omega
  have B1 : ∀ j, j < 4 * q + 1 → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q) with h | h
    · exact hB j h
    · have hj4 : j = 4 * q := by omega
      subst hj4
      omega
  -- step 4q+1
  obtain ⟨a1, b1, c1, d1, M2⟩ := p302_one_step (4 * q + 1) (17 * q + 4) (17 * q + 5)
    (17 * q + 6) (17 * q + 7) (17 * q + 8) M1 (by omega) (by omega) (by omega) (by omega)
    (by
      intro k hk j hj hkj
      have := B1 j hj
      omega)
    (by
      intro k h1 h2 q1 q2 q3
      exfalso
      omega)
  have e1 : p302_e (4 * q + 1) = 68 * q + 26 := by
    show p302_a (4 * q + 1) + p302_b (4 * q + 1) + p302_c (4 * q + 1) + p302_d (4 * q + 1) = _
    omega
  have B2 : ∀ j, j < 4 * q + 2 → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q + 1) with h | h
    · exact B1 j h
    · have hj4 : j = 4 * q + 1 := by omega
      subst hj4
      omega
  -- step 4q+2
  have M2' : ∀ k, k ∈ p302_pl (4 * q + 2) ↔ (1 ≤ k ∧ k ≤ 17 * q + 8) ∨
      ∃ j, j < 4 * q + 2 ∧ k = p302_e j := M2
  have hq := B2 q (by omega)
  have mid : 17 * q + 9 ≤ p302_a (4 * q + 2) ∧ p302_a (4 * q + 2) ≤ 17 * q + 10 ∧
      17 * q + 10 ≤ p302_b (4 * q + 2) ∧ p302_b (4 * q + 2) ≤ 17 * q + 11 ∧
      17 * q + 11 ≤ p302_c (4 * q + 2) ∧ p302_c (4 * q + 2) ≤ 17 * q + 12 ∧
      p302_d (4 * q + 2) = 17 * q + 13 ∧
      p302_e (4 * q + 2) + p302_e q = 85 * q + 55 ∧
      ∀ k, k ∈ p302_pl (4 * q + 2 + 1) ↔ (1 ≤ k ∧ k ≤ 17 * q + 13) ∨
        ∃ j, j < 4 * q + 2 + 1 ∧ k = p302_e j := by
    have he : p302_e (4 * q + 2) =
        p302_a (4 * q + 2) + p302_b (4 * q + 2) + p302_c (4 * q + 2) + p302_d (4 * q + 2) :=
      rfl
    rcases (show p302_e q = 17 * q + 9 ∨ p302_e q = 17 * q + 10 ∨ p302_e q = 17 * q + 11 ∨
        p302_e q = 17 * q + 12 by omega) with h | h | h | h
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p302_mid q M2' B2 (17 * q + 10) (17 * q + 11)
        (17 * q + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p302_mid q M2' B2 (17 * q + 9) (17 * q + 11)
        (17 * q + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p302_mid q M2' B2 (17 * q + 9) (17 * q + 10)
        (17 * q + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p302_mid q M2' B2 (17 * q + 9) (17 * q + 10)
        (17 * q + 11) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
  obtain ⟨a2l, a2u, b2l, b2u, c2l, c2u, d2, e2, M3⟩ := mid
  have B3 : ∀ j, j < 4 * q + 3 → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q + 2) with h | h
    · exact B2 j h
    · have hj4 : j = 4 * q + 2 := by omega
      subst hj4
      omega
  have M3' : ∀ k, k ∈ p302_pl (4 * q + 3) ↔ (1 ≤ k ∧ k ≤ 17 * q + 13) ∨
      ∃ j, j < 4 * q + 3 ∧ k = p302_e j := M3
  -- step 4q+3
  obtain ⟨a3, b3, c3, d3, M4⟩ := p302_one_step (4 * q + 3) (17 * q + 13) (17 * q + 14)
    (17 * q + 15) (17 * q + 16) (17 * q + 17) M3' (by omega) (by omega) (by omega) (by omega)
    (by
      intro k hk j hj hkj
      have := B3 j hj
      omega)
    (by
      intro k h1 h2 q1 q2 q3
      exfalso
      omega)
  have e3 : p302_e (4 * q + 3) = 68 * q + 62 := by
    show p302_a (4 * q + 3) + p302_b (4 * q + 3) + p302_c (4 * q + 3) + p302_d (4 * q + 3) = _
    omega
  have B4 : ∀ j, j < 4 * q + 4 → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q + 3) with h | h
    · exact B3 j h
    · have hj4 : j = 4 * q + 3 := by omega
      subst hj4
      omega
  exact ⟨⟨a0, b0, c0, d0, e0⟩, ⟨a1, b1, c1, d1, e1⟩,
    ⟨a2l, a2u, b2l, b2u, c2l, c2u, d2, by omega, by omega⟩, ⟨a3, b3, c3, d3, e3⟩, M4, B4⟩

theorem p302_inv (q : ℕ) :
    (∀ k, k ∈ p302_pl (4 * q) ↔ (1 ≤ k ∧ k ≤ 17 * q) ∨ ∃ j, j < 4 * q ∧ k = p302_e j) ∧
    (∀ j, j < 4 * q → 17 * j + 9 ≤ p302_e j ∧ p302_e j ≤ 17 * j + 12) := by
  induction q with
  | zero =>
    refine ⟨fun k => ?_, fun j hj => by omega⟩
    have h0 : p302_pl (4 * 0) = ∅ := rfl
    rw [h0]
    constructor
    · intro h
      simp at h
    · rintro (h | ⟨j, hj, _⟩) <;> omega
  | succ q ih =>
    have h := p302_block q ih.1 ih.2
    rw [show 4 * (q + 1) = 4 * q + 4 by ring, show 17 * (q + 1) = 17 * q + 17 by ring]
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem p302_ineq (n : ℕ) :
      (0 ≤ 17 * ((n : ℤ) + 1) - 11 - 4 * (p302_a n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 11 - 4 * (p302_a n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 7 - 4 * (p302_b n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 7 - 4 * (p302_b n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 3 - 4 * (p302_c n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 3 - 4 * (p302_c n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) + 1 - 4 * (p302_d n : ℤ) ∧
        17 * ((n : ℤ) + 1) + 1 - 4 * (p302_d n : ℤ) ≤ 3) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 5 - (p302_e n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 5 - (p302_e n : ℤ) ≤ 3) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  obtain ⟨h0, h1, h2, h3, -, -⟩ := p302_block q (p302_inv q).1 (p302_inv q).2
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Nat.add_zero]
    push_cast
    omega
  · push_cast
    omega
  · push_cast
    omega
  · push_cast
    omega

theorem p302_state_succ (n : ℕ) : state (n + 1) = p302_F (state n).2.2.2.2.2 := by
  exact rfl

theorem p302_bridge0 : state 0 = p302_F ∅ := by
  obtain ⟨hA, hB, hC, hD⟩ := p302_step4 ∅ 1 2 3 4 (by omega) (by omega) (by omega) (by omega)
    (Finset.notMem_empty 1) (Finset.notMem_empty 2) (Finset.notMem_empty 3)
    (Finset.notMem_empty 4)
    (by
      intro k hk1 hk2 q1 q2 q3
      exfalso
      omega)
  have e5 : p302_sA ∅ + p302_sB ∅ + p302_sC ∅ + p302_sD ∅ = 10 := by omega
  have hS : (insert 10 (insert 4 (insert 3 (insert 2 (insert 1 (∅ : Finset ℕ))))) : Finset ℕ) =
      ({1, 2, 3, 4, 10} : Finset ℕ) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
    omega
  have hF : p302_F ∅ = (1, 2, 3, 4, 10, ({1, 2, 3, 4, 10} : Finset ℕ)) := by
    unfold p302_F
    rw [e5, hA, hB, hC, hD, hS]
  have h0 : state 0 = (1, 2, 3, 4, 10, ({1, 2, 3, 4, 10} : Finset ℕ)) := rfl
  exact h0.trans hF.symm

theorem p302_bridge (n : ℕ) : state n = p302_F (p302_pl n) := by
  induction n with
  | zero => exact p302_bridge0
  | succ n ih =>
    have hU0 := congrArg (fun s : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ => s.2.2.2.2.2) ih
    have hU : (state n).2.2.2.2.2 = p302_pl (n + 1) := hU0
    have h2 := congrArg p302_F hU
    exact (p302_state_succ n).trans h2

theorem p302_a_eq (n : ℕ) : a n = p302_a n := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ => s.1) (p302_bridge n)
  exact h

theorem p302_b_eq (n : ℕ) : b n = p302_b n := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ => s.2.1) (p302_bridge n)
  exact h

theorem p302_c_eq (n : ℕ) : c n = p302_c n := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ => s.2.2.1) (p302_bridge n)
  exact h

theorem p302_d_eq (n : ℕ) : d n = p302_d n := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ => s.2.2.2.1) (p302_bridge n)
  exact h

theorem p302_e_eq (n : ℕ) : e n = p302_e n := by
  have h := congrArg (fun s : ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ => s.2.2.2.2.1) (p302_bridge n)
  exact h

end OeisA299638Corrected

open OMA.S_oeis_a299638 OeisA299638Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a299638.main := by
  intro n
  rw [p302_a_eq n, p302_b_eq n, p302_c_eq n, p302_d_eq n, p302_e_eq n]
  exact p302_ineq n
