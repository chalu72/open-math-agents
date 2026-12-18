import OMAStatements.S_oeis_a299641

import Mathlib

/-!
# A299641: Kimberling's five inequalities (bound 4 for c), Wu's recurrence and g.f.

Block structure: the steps 4q..4q+3 place exactly the numbers 17q+1..17q+17 other than e(q), and
17j+9 <= e(j) <= 17j+12 for every j.
-/

namespace A299641Corrected
open OMA.S_oeis_a299641 PowerSeries

theorem p143_leastNew_eq (S : Finset ℕ) (m : ℕ) (h0 : 0 < m) (hm : m ∉ S)
    (hlt : ∀ k, 0 < k → k < m → k ∈ S) : leastNew S = m := by
  unfold leastNew
  have hne : ({k : ℕ | 0 < k ∧ k ∉ S} : Set ℕ).Nonempty := ⟨m, h0, hm⟩
  have h1 : 0 < sInf {k : ℕ | 0 < k ∧ k ∉ S} ∧ sInf {k : ℕ | 0 < k ∧ k ∉ S} ∉ S :=
    Nat.sInf_mem hne
  have h2 : sInf {k : ℕ | 0 < k ∧ k ∉ S} ≤ m := Nat.sInf_le ⟨h0, hm⟩
  by_contra hc
  exact h1.2 (hlt _ h1.1 (by omega))

theorem p143_step4 (S : Finset ℕ) (x1 x2 x3 x4 : ℕ) (h0 : 0 < x1) (h12 : x1 < x2)
    (h23 : x2 < x3) (h34 : x3 < x4) (n1 : x1 ∉ S) (n2 : x2 ∉ S) (n3 : x3 ∉ S) (n4 : x4 ∉ S)
    (hin : ∀ k, 0 < k → k < x4 → k ≠ x1 → k ≠ x2 → k ≠ x3 → k ∈ S) :
    stepA S = x1 ∧ stepB S = x2 ∧ stepC S = x3 ∧ stepD S = x4 := by
  have hA : stepA S = x1 :=
    p143_leastNew_eq S x1 h0 n1
      (fun k hk1 hk2 => hin k hk1 (by omega) (by omega) (by omega) (by omega))
  have hB : stepB S = x2 := by
    unfold stepB
    rw [hA]
    apply p143_leastNew_eq _ _ (by omega)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, n2⟩
    · intro k hk1 hk2
      simp only [Finset.mem_insert]
      by_cases q1 : k = x1
      · exact Or.inl q1
      · exact Or.inr (hin k hk1 (by omega) q1 (by omega) (by omega))
  have hC : stepC S = x3 := by
    unfold stepC
    rw [hA, hB]
    apply p143_leastNew_eq _ _ (by omega)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, by omega, n3⟩
    · intro k hk1 hk2
      simp only [Finset.mem_insert]
      by_cases q2 : k = x2
      · exact Or.inl q2
      by_cases q1 : k = x1
      · exact Or.inr (Or.inl q1)
      exact Or.inr (Or.inr (hin k hk1 (by omega) q1 q2 (by omega)))
  have hD : stepD S = x4 := by
    unfold stepD
    rw [hA, hB, hC]
    apply p143_leastNew_eq _ _ (by omega)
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

theorem p143_placed_succ (n : ℕ) : placed (n + 1) = insert (e n) (insert (d n) (insert (c n)
    (insert (b n) (insert (a n) (placed n))))) := rfl

theorem p143_one_step (n L x1 x2 x3 x4 : ℕ)
    (hMem : ∀ k, k ∈ placed n ↔ (1 ≤ k ∧ k ≤ L) ∨ ∃ j, j < n ∧ k = e j)
    (h0 : L < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (hn : ∀ k, (k = x1 ∨ k = x2 ∨ k = x3 ∨ k = x4) → ∀ j, j < n → k ≠ e j)
    (hgap : ∀ k, L < k → k < x4 → k ≠ x1 → k ≠ x2 → k ≠ x3 → ∃ j, j < n ∧ k = e j) :
    a n = x1 ∧ b n = x2 ∧ c n = x3 ∧ d n = x4 ∧
      ∀ k, k ∈ placed (n + 1) ↔ (1 ≤ k ∧ k ≤ x4) ∨ ∃ j, j < n + 1 ∧ k = e j := by
  have hnot : ∀ k, L < k → (k = x1 ∨ k = x2 ∨ k = x3 ∨ k = x4) → k ∉ placed n := by
    intro k hk hx hmem
    rcases (hMem k).1 hmem with h | ⟨j, hj, hkj⟩
    · omega
    · exact hn k hx j hj hkj
  obtain ⟨hA, hB, hC, hD⟩ := p143_step4 (placed n) x1 x2 x3 x4 (by omega) h12 h23 h34
    (hnot _ (by omega) (Or.inl rfl)) (hnot _ (by omega) (Or.inr (Or.inl rfl)))
    (hnot _ (by omega) (Or.inr (Or.inr (Or.inl rfl))))
    (hnot _ (by omega) (Or.inr (Or.inr (Or.inr rfl))))
    (by
      intro k hk1 hk2 q1 q2 q3
      rw [hMem]
      by_cases hL : k ≤ L
      · exact Or.inl ⟨by omega, hL⟩
      · exact Or.inr (hgap k (by omega) hk2 q1 q2 q3))
  have ha : a n = x1 := hA
  have hb : b n = x2 := hB
  have hc : c n = x3 := hC
  have hd : d n = x4 := hD
  refine ⟨ha, hb, hc, hd, ?_⟩
  intro k
  rw [p143_placed_succ, ha, hb, hc, hd]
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

theorem p143_mid (q : ℕ)
    (hMem : ∀ k, k ∈ placed (4 * q + 2) ↔ (1 ≤ k ∧ k ≤ 17 * q + 8) ∨
      ∃ j, j < 4 * q + 2 ∧ k = e j)
    (hB : ∀ j, j < 4 * q + 2 → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12)
    (x1 x2 x3 : ℕ) (hx1 : 17 * q + 8 < x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (hx3 : x3 ≤ 17 * q + 12) (hne : e q ≠ x1 ∧ e q ≠ x2 ∧ e q ≠ x3) :
    a (4 * q + 2) = x1 ∧ b (4 * q + 2) = x2 ∧ c (4 * q + 2) = x3 ∧
      d (4 * q + 2) = 17 * q + 13 ∧
      ∀ k, k ∈ placed (4 * q + 2 + 1) ↔ (1 ≤ k ∧ k ≤ 17 * q + 13) ∨
        ∃ j, j < 4 * q + 2 + 1 ∧ k = e j := by
  have hq := hB q (by omega)
  apply p143_one_step (4 * q + 2) (17 * q + 8) x1 x2 x3 (17 * q + 13) hMem hx1 h12 h23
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

theorem p143_block (q : ℕ)
    (hMem : ∀ k, k ∈ placed (4 * q) ↔ (1 ≤ k ∧ k ≤ 17 * q) ∨ ∃ j, j < 4 * q ∧ k = e j)
    (hB : ∀ j, j < 4 * q → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12) :
    (a (4 * q) = 17 * q + 1 ∧ b (4 * q) = 17 * q + 2 ∧ c (4 * q) = 17 * q + 3 ∧
      d (4 * q) = 17 * q + 4 ∧ e (4 * q) = 68 * q + 10) ∧
    (a (4 * q + 1) = 17 * q + 5 ∧ b (4 * q + 1) = 17 * q + 6 ∧ c (4 * q + 1) = 17 * q + 7 ∧
      d (4 * q + 1) = 17 * q + 8 ∧ e (4 * q + 1) = 68 * q + 26) ∧
    (17 * q + 9 ≤ a (4 * q + 2) ∧ a (4 * q + 2) ≤ 17 * q + 10 ∧
      17 * q + 10 ≤ b (4 * q + 2) ∧ b (4 * q + 2) ≤ 17 * q + 11 ∧
      17 * q + 11 ≤ c (4 * q + 2) ∧ c (4 * q + 2) ≤ 17 * q + 12 ∧
      d (4 * q + 2) = 17 * q + 13 ∧
      68 * q + 43 ≤ e (4 * q + 2) ∧ e (4 * q + 2) ≤ 68 * q + 46) ∧
    (a (4 * q + 3) = 17 * q + 14 ∧ b (4 * q + 3) = 17 * q + 15 ∧
      c (4 * q + 3) = 17 * q + 16 ∧ d (4 * q + 3) = 17 * q + 17 ∧
      e (4 * q + 3) = 68 * q + 62) ∧
    (∀ k, k ∈ placed (4 * q + 4) ↔ (1 ≤ k ∧ k ≤ 17 * q + 17) ∨
      ∃ j, j < 4 * q + 4 ∧ k = e j) ∧
    (∀ j, j < 4 * q + 4 → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12) := by
  -- step 4q
  obtain ⟨a0, b0, c0, d0, M1⟩ := p143_one_step (4 * q) (17 * q) (17 * q + 1) (17 * q + 2)
    (17 * q + 3) (17 * q + 4) hMem (by omega) (by omega) (by omega) (by omega)
    (by
      intro k hk j hj hkj
      have := hB j hj
      omega)
    (by
      intro k h1 h2 q1 q2 q3
      exfalso
      omega)
  have e0 : e (4 * q) = 68 * q + 10 := by
    show a (4 * q) + b (4 * q) + c (4 * q) + d (4 * q) = _
    omega
  have B1 : ∀ j, j < 4 * q + 1 → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q) with h | h
    · exact hB j h
    · have hj4 : j = 4 * q := by omega
      subst hj4
      omega
  -- step 4q+1
  obtain ⟨a1, b1, c1, d1, M2⟩ := p143_one_step (4 * q + 1) (17 * q + 4) (17 * q + 5)
    (17 * q + 6) (17 * q + 7) (17 * q + 8) M1 (by omega) (by omega) (by omega) (by omega)
    (by
      intro k hk j hj hkj
      have := B1 j hj
      omega)
    (by
      intro k h1 h2 q1 q2 q3
      exfalso
      omega)
  have e1 : e (4 * q + 1) = 68 * q + 26 := by
    show a (4 * q + 1) + b (4 * q + 1) + c (4 * q + 1) + d (4 * q + 1) = _
    omega
  have B2 : ∀ j, j < 4 * q + 2 → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q + 1) with h | h
    · exact B1 j h
    · have hj4 : j = 4 * q + 1 := by omega
      subst hj4
      omega
  -- step 4q+2
  have M2' : ∀ k, k ∈ placed (4 * q + 2) ↔ (1 ≤ k ∧ k ≤ 17 * q + 8) ∨
      ∃ j, j < 4 * q + 2 ∧ k = e j := M2
  have hq := B2 q (by omega)
  have mid : 17 * q + 9 ≤ a (4 * q + 2) ∧ a (4 * q + 2) ≤ 17 * q + 10 ∧
      17 * q + 10 ≤ b (4 * q + 2) ∧ b (4 * q + 2) ≤ 17 * q + 11 ∧
      17 * q + 11 ≤ c (4 * q + 2) ∧ c (4 * q + 2) ≤ 17 * q + 12 ∧
      d (4 * q + 2) = 17 * q + 13 ∧
      e (4 * q + 2) + e q = 85 * q + 55 ∧
      ∀ k, k ∈ placed (4 * q + 2 + 1) ↔ (1 ≤ k ∧ k ≤ 17 * q + 13) ∨
        ∃ j, j < 4 * q + 2 + 1 ∧ k = e j := by
    have he : e (4 * q + 2) = a (4 * q + 2) + b (4 * q + 2) + c (4 * q + 2) + d (4 * q + 2) :=
      rfl
    rcases (show e q = 17 * q + 9 ∨ e q = 17 * q + 10 ∨ e q = 17 * q + 11 ∨
        e q = 17 * q + 12 by omega) with h | h | h | h
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p143_mid q M2' B2 (17 * q + 10) (17 * q + 11)
        (17 * q + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p143_mid q M2' B2 (17 * q + 9) (17 * q + 11)
        (17 * q + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p143_mid q M2' B2 (17 * q + 9) (17 * q + 10)
        (17 * q + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
    · obtain ⟨a2, b2, c2, d2, M3⟩ := p143_mid q M2' B2 (17 * q + 9) (17 * q + 10)
        (17 * q + 11) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2, by omega, M3⟩
  obtain ⟨a2l, a2u, b2l, b2u, c2l, c2u, d2, e2, M3⟩ := mid
  have B3 : ∀ j, j < 4 * q + 3 → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q + 2) with h | h
    · exact B2 j h
    · have hj4 : j = 4 * q + 2 := by omega
      subst hj4
      omega
  have M3' : ∀ k, k ∈ placed (4 * q + 3) ↔ (1 ≤ k ∧ k ≤ 17 * q + 13) ∨
      ∃ j, j < 4 * q + 3 ∧ k = e j := M3
  -- step 4q+3
  obtain ⟨a3, b3, c3, d3, M4⟩ := p143_one_step (4 * q + 3) (17 * q + 13) (17 * q + 14)
    (17 * q + 15) (17 * q + 16) (17 * q + 17) M3' (by omega) (by omega) (by omega) (by omega)
    (by
      intro k hk j hj hkj
      have := B3 j hj
      omega)
    (by
      intro k h1 h2 q1 q2 q3
      exfalso
      omega)
  have e3 : e (4 * q + 3) = 68 * q + 62 := by
    show a (4 * q + 3) + b (4 * q + 3) + c (4 * q + 3) + d (4 * q + 3) = _
    omega
  have B4 : ∀ j, j < 4 * q + 4 → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12 := by
    intro j hj
    rcases Nat.lt_or_ge j (4 * q + 3) with h | h
    · exact B3 j h
    · have hj4 : j = 4 * q + 3 := by omega
      subst hj4
      omega
  exact ⟨⟨a0, b0, c0, d0, e0⟩, ⟨a1, b1, c1, d1, e1⟩,
    ⟨a2l, a2u, b2l, b2u, c2l, c2u, d2, by omega, by omega⟩, ⟨a3, b3, c3, d3, e3⟩, M4, B4⟩

theorem p143_inv (q : ℕ) :
    (∀ k, k ∈ placed (4 * q) ↔ (1 ≤ k ∧ k ≤ 17 * q) ∨ ∃ j, j < 4 * q ∧ k = e j) ∧
    (∀ j, j < 4 * q → 17 * j + 9 ≤ e j ∧ e j ≤ 17 * j + 12) := by
  induction q with
  | zero =>
    refine ⟨fun k => ?_, fun j hj => by omega⟩
    have h0 : placed (4 * 0) = ∅ := rfl
    rw [h0]
    constructor
    · intro h
      simp at h
    · rintro (h | ⟨j, hj, _⟩) <;> omega
  | succ q ih =>
    have h := p143_block q ih.1 ih.2
    rw [show 4 * (q + 1) = 4 * q + 4 by ring, show 17 * (q + 1) = 17 * q + 17 by ring]
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem p143_ineq (n : ℕ) :
      (0 ≤ 17 * ((n : ℤ) + 1) - 11 - 4 * (a n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 11 - 4 * (a n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 7 - 4 * (b n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 7 - 4 * (b n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 3 - 4 * (c n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 3 - 4 * (c n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) + 1 - 4 * (d n : ℤ) ∧
        17 * ((n : ℤ) + 1) + 1 - 4 * (d n : ℤ) ≤ 3) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 5 - (e n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 5 - (e n : ℤ) ≤ 3) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  obtain ⟨h0, h1, h2, h3, -, -⟩ := p143_block q (p143_inv q).1 (p143_inv q).2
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

theorem p143_dvals (q : ℕ) : d (4 * q) = 17 * q + 4 ∧ d (4 * q + 1) = 17 * q + 8 ∧
    d (4 * q + 2) = 17 * q + 13 ∧ d (4 * q + 3) = 17 * q + 17 := by
  obtain ⟨h0, h1, h2, h3, -, -⟩ := p143_block q (p143_inv q).1 (p143_inv q).2
  exact ⟨h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.2.2.2.1, h3.2.2.2.1⟩

theorem p143_d4 (n : ℕ) : d (n + 4) = d n + 17 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have h := p143_dvals q
  have h' := p143_dvals (q + 1)
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · show d (4 * (q + 1)) = d (4 * q) + 17
    omega
  · rw [show 4 * q + 1 + 4 = 4 * (q + 1) + 1 by ring]
    omega
  · rw [show 4 * q + 2 + 4 = 4 * (q + 1) + 2 by ring]
    omega
  · rw [show 4 * q + 3 + 4 = 4 * (q + 1) + 3 by ring]
    omega

end A299641Corrected

open OMA.S_oeis_a299641 A299641Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299641.main := by
  refine ⟨fun n => p143_ineq n, ?_, ?_⟩
  · have hC : ∀ m : ℕ, [m.AtLeastTwo] →
        (OfNat.ofNat m : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat m) :=
      fun m _ => (map_ofNat PowerSeries.C m).symm
    have h1 : PowerSeries.mk (fun n => (d n : ℤ)) *
        (PowerSeries.X ^ 5 - PowerSeries.X ^ 4 - PowerSeries.X + 1 : PowerSeries ℤ) =
        PowerSeries.mk (fun n => (d n : ℤ)) * PowerSeries.X ^ 5 -
          PowerSeries.mk (fun n => (d n : ℤ)) * PowerSeries.X ^ 4 -
          PowerSeries.mk (fun n => (d n : ℤ)) * PowerSeries.X ^ 1 +
          PowerSeries.mk (fun n => (d n : ℤ)) := by ring
    have h2 : (4 * PowerSeries.X ^ 3 + 5 * PowerSeries.X ^ 2 + 4 * PowerSeries.X + 4 :
        PowerSeries ℤ) = PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.C 5 * PowerSeries.X ^ 2
          + PowerSeries.C 4 * PowerSeries.X ^ 1 + PowerSeries.C 4 := by
      rw [← hC 4, ← hC 5]
      ring
    have dv0 := p143_dvals 0
    have dv1 := p143_dvals 1
    norm_num at dv0 dv1
    rw [h1, h2]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
      PowerSeries.coeff_mk]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [dv0, dv1]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have r1 : d (m + 4) = d m + 17 := p143_d4 m
      have r2 : d (m + 5) = d (m + 1) + 17 := p143_d4 (m + 1)
      split_ifs <;> first | omega | contradiction |
        (simp only [show m + 5 - 5 = m by omega, show m + 5 - 4 = m + 1 by omega,
          show m + 5 - 1 = m + 4 by omega]
         omega)
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have r1 : d (m + 4) = d m + 17 := p143_d4 m
    have r2 : d (m + 5) = d (m + 1) + 17 := p143_d4 (m + 1)
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 - 5 = m by omega]
    omega
