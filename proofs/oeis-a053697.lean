import OMAStatements.S_oeis_a053697

import Mathlib

/-!
# OEIS A053697: Barker's recurrence for n > 9 and the g.f.

From n = 7 on the base-11 digits of v(n) have period 6 in n, each class growing by one block 84; three carry identities give
a(2k+8) = 10 a(2k+5) + 14 and a(2k+9) = 10 a(2k+6) + 7, hence the recurrence for n >= 10.
-/

namespace A053697Corrected
open OMA.S_oeis_a053697 PowerSeries

def rd_p49 (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 11 x)

theorem a_eq_p49 (n : ℕ) : a n = rd_p49 (v n) := rfl

theorem digits_cons_p49 (y d : ℕ) (hd0 : 0 < d) (hd : d < 11) :
    Nat.digits 11 (11 * y + d) = d :: Nat.digits 11 y := by
  have h1 : (11 * y + d) % 11 = d := by omega
  have h2 : (11 * y + d) / 11 = y := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), h1, h2]

theorem inv_cons_p49 (y d e : ℕ) (hd0 : 0 < d) (hd : d < 11) (he : d ^ 9 % 11 = e) :
    inv (11 * y + d) = e + 11 * inv y := by
  have hne : d ≠ 0 := by omega
  unfold inv
  rw [digits_cons_p49 y d hd0 hd]
  simp [hne, Nat.ofDigits_cons, he]

theorem rd_cons_p49 (y d : ℕ) (hd0 : 0 < d) (hd : d < 11) :
    rd_p49 (11 * y + d) = d + 10 * rd_p49 y := by
  unfold rd_p49
  rw [digits_cons_p49 y d hd0 hd]
  simp [Nat.ofDigits_cons]

theorem inv_zero_p49 : inv 0 = 0 := by
  simp [inv]

theorem rd_zero_p49 : rd_p49 0 = 0 := by
  simp [rd_p49]

theorem inv_dig_p49 (d e : ℕ) (hd0 : 0 < d) (hd : d < 11) (he : d ^ 9 % 11 = e) : inv d = e := by
  have h := inv_cons_p49 0 d e hd0 hd he
  simpa [inv_zero_p49] using h

theorem rd_dig_p49 (d : ℕ) (hd0 : 0 < d) (hd : d < 11) : rd_p49 d = d := by
  have h := rd_cons_p49 0 d hd0 hd
  simpa [rd_zero_p49] using h

theorem inv4_p49 (y : ℕ) : inv (11 * y + 4) = 3 + 11 * inv y :=
  inv_cons_p49 y 4 3 (by norm_num) (by norm_num) (by norm_num)

theorem inv7_p49 (y : ℕ) : inv (11 * y + 7) = 8 + 11 * inv y :=
  inv_cons_p49 y 7 8 (by norm_num) (by norm_num) (by norm_num)

theorem inv8_p49 (y : ℕ) : inv (11 * y + 8) = 7 + 11 * inv y :=
  inv_cons_p49 y 8 7 (by norm_num) (by norm_num) (by norm_num)

theorem rd4_p49 (y : ℕ) : rd_p49 (11 * y + 4) = 4 + 10 * rd_p49 y :=
  rd_cons_p49 y 4 (by norm_num) (by norm_num)

theorem rd7_p49 (y : ℕ) : rd_p49 (11 * y + 7) = 7 + 10 * rd_p49 y :=
  rd_cons_p49 y 7 (by norm_num) (by norm_num)

theorem rd8_p49 (y : ℕ) : rd_p49 (11 * y + 8) = 8 + 10 * rd_p49 y :=
  rd_cons_p49 y 8 (by norm_num) (by norm_num)

theorem inv_1_p49 : inv 1 = 1 := inv_dig_p49 1 1 (by norm_num) (by norm_num) (by norm_num)
theorem inv_2_p49 : inv 2 = 6 := inv_dig_p49 2 6 (by norm_num) (by norm_num) (by norm_num)
theorem inv_8_p49 : inv 8 = 7 := inv_dig_p49 8 7 (by norm_num) (by norm_num) (by norm_num)
theorem inv_9_p49 : inv 9 = 5 := inv_dig_p49 9 5 (by norm_num) (by norm_num) (by norm_num)

theorem inv_14_p49 : inv 14 = 15 := by
  have h := inv_cons_p49 1 3 4 (by norm_num) (by norm_num) (by norm_num)
  rw [inv_1_p49] at h
  exact h

theorem inv_15_p49 : inv 15 = 14 := by
  have h := inv4_p49 1
  rw [inv_1_p49] at h
  exact h

theorem inv_29_p49 : inv 29 = 74 := by
  have h := inv7_p49 2
  rw [inv_2_p49] at h
  exact h

theorem inv_103_p49 : inv 103 = 58 := by
  have h := inv4_p49 9
  rw [inv_9_p49] at h
  exact h

theorem rd_1_p49 : rd_p49 1 = 1 := rd_dig_p49 1 (by norm_num) (by norm_num)
theorem rd_2_p49 : rd_p49 2 = 2 := rd_dig_p49 2 (by norm_num) (by norm_num)
theorem rd_8_p49 : rd_p49 8 = 8 := rd_dig_p49 8 (by norm_num) (by norm_num)
theorem rd_9_p49 : rd_p49 9 = 9 := rd_dig_p49 9 (by norm_num) (by norm_num)

theorem rd_14_p49 : rd_p49 14 = 13 := by
  have h := rd_cons_p49 1 3 (by norm_num) (by norm_num)
  rw [rd_1_p49] at h
  exact h

theorem rd_15_p49 : rd_p49 15 = 14 := by
  have h := rd4_p49 1
  rw [rd_1_p49] at h
  exact h

theorem rd_29_p49 : rd_p49 29 = 27 := by
  have h := rd7_p49 2
  rw [rd_2_p49] at h
  exact h

theorem rd_103_p49 : rd_p49 103 = 94 := by
  have h := rd4_p49 9
  rw [rd_9_p49] at h
  exact h

theorem v_succ_p49 (n : ℕ) : v (n + 2) = v (n + 1) + inv (v (n + 1)) := rfl

theorem v0_p49 : v 0 = 0 := rfl
theorem v1_p49 : v 1 = 1 := rfl

theorem v2_p49 : v 2 = 2 := by
  have h := v_succ_p49 0
  rw [v1_p49, inv_1_p49] at h
  exact h

theorem v3_p49 : v 3 = 8 := by
  have h := v_succ_p49 1
  rw [v2_p49, inv_2_p49] at h
  exact h

theorem v4_p49 : v 4 = 15 := by
  have h := v_succ_p49 2
  rw [v3_p49, inv_8_p49] at h
  exact h

theorem v5_p49 : v 5 = 29 := by
  have h := v_succ_p49 3
  rw [v4_p49, inv_15_p49] at h
  exact h

theorem v6_p49 : v 6 = 103 := by
  have h := v_succ_p49 4
  rw [v5_p49, inv_29_p49] at h
  exact h

theorem v7_p49 : v 7 = 161 := by
  have h := v_succ_p49 5
  rw [v6_p49, inv_103_p49] at h
  exact h

def W_p49 (s : ℕ) : ℕ → ℕ
  | 0 => s
  | j + 1 => 11 * (11 * W_p49 s j + 8) + 4

theorem W_zero_p49 (s : ℕ) : W_p49 s 0 = s := rfl

theorem W_def_p49 (s j : ℕ) : W_p49 s (j + 1) = 11 * (11 * W_p49 s j + 8) + 4 := rfl

theorem W_succ_p49 (s j : ℕ) : W_p49 s (j + 1) = 121 * W_p49 s j + 92 := by
  rw [W_def_p49]
  omega

theorem inv_W_p49 (s j : ℕ) : inv (W_p49 s (j + 1)) = 121 * inv (W_p49 s j) + 80 := by
  rw [W_def_p49, inv4_p49, inv8_p49]
  omega

theorem rd_W_p49 (s j : ℕ) : rd_p49 (W_p49 s (j + 1)) = 100 * rd_p49 (W_p49 s j) + 84 := by
  rw [W_def_p49, rd4_p49, rd8_p49]
  omega

theorem L1_p49 (j : ℕ) : W_p49 14 j + inv (W_p49 14 j) = 11 * W_p49 2 j + 7 := by
  induction j with
  | zero => rw [W_zero_p49, W_zero_p49, inv_14_p49]
  | succ j ih =>
    rw [inv_W_p49, W_succ_p49, W_succ_p49]
    omega

theorem L2_p49 (j : ℕ) : W_p49 103 j = 11 * (W_p49 2 j + inv (W_p49 2 j)) + 15 := by
  induction j with
  | zero => rw [W_zero_p49, W_zero_p49, inv_2_p49]
  | succ j ih =>
    rw [inv_W_p49, W_succ_p49, W_succ_p49]
    omega

theorem L3_p49 (j : ℕ) : W_p49 103 j + inv (W_p49 103 j) = 11 * W_p49 14 j + 7 := by
  induction j with
  | zero => rw [W_zero_p49, W_zero_p49, inv_103_p49]
  | succ j ih =>
    rw [inv_W_p49, W_succ_p49, W_succ_p49]
    omega

theorem S1_p49 (n j : ℕ) (h : v (n + 1) = 11 * W_p49 14 j + 7) : v (n + 2) = W_p49 2 (j + 1) := by
  have h1 := L1_p49 j
  rw [v_succ_p49, h, inv7_p49, W_succ_p49]
  omega

theorem S2_p49 (n j : ℕ) (h : v (n + 1) = W_p49 2 (j + 1)) : v (n + 2) = 11 * W_p49 103 j + 7 := by
  have h1 := L2_p49 j
  rw [v_succ_p49, h, inv_W_p49, W_succ_p49]
  omega

theorem S3_p49 (n j : ℕ) (h : v (n + 1) = 11 * W_p49 103 j + 7) :
    v (n + 2) = W_p49 14 (j + 1) := by
  have h1 := L3_p49 j
  rw [v_succ_p49, h, inv7_p49, W_succ_p49]
  omega

theorem S4_p49 (n j : ℕ) (h : v (n + 1) = W_p49 14 (j + 1)) :
    v (n + 2) = 11 * W_p49 2 (j + 1) + 7 := by
  have h1 := L1_p49 j
  rw [v_succ_p49, h, inv_W_p49, W_succ_p49, W_succ_p49]
  omega

theorem S5_p49 (n j : ℕ) (h : v (n + 1) = 11 * W_p49 2 (j + 1) + 7) :
    v (n + 2) = W_p49 103 (j + 1) := by
  have h1 := L2_p49 (j + 1)
  rw [v_succ_p49, h, inv7_p49]
  omega

theorem S6_p49 (n j : ℕ) (h : v (n + 1) = W_p49 103 (j + 1)) :
    v (n + 2) = 11 * W_p49 14 (j + 1) + 7 := by
  have h1 := L3_p49 (j + 1)
  rw [v_succ_p49, h]
  omega

theorem chain_p49 (n j : ℕ) (h : v (n + 1) = 11 * W_p49 14 j + 7) :
    v (n + 2) = W_p49 2 (j + 1) ∧ v (n + 3) = 11 * W_p49 103 j + 7 ∧
    v (n + 4) = W_p49 14 (j + 1) ∧ v (n + 5) = 11 * W_p49 2 (j + 1) + 7 ∧
    v (n + 6) = W_p49 103 (j + 1) ∧ v (n + 7) = 11 * W_p49 14 (j + 1) + 7 := by
  have h2 : v (n + 2) = W_p49 2 (j + 1) := S1_p49 n j h
  have h3 : v (n + 3) = 11 * W_p49 103 j + 7 := S2_p49 (n + 1) j h2
  have h4 : v (n + 4) = W_p49 14 (j + 1) := S3_p49 (n + 2) j h3
  have h5 : v (n + 5) = 11 * W_p49 2 (j + 1) + 7 := S4_p49 (n + 3) j h4
  have h6 : v (n + 6) = W_p49 103 (j + 1) := S5_p49 (n + 4) j h5
  have h7 : v (n + 7) = 11 * W_p49 14 (j + 1) + 7 := S6_p49 (n + 5) j h6
  exact ⟨h2, h3, h4, h5, h6, h7⟩

theorem v_class_p49 (j : ℕ) : v (6 * j + 6 + 1) = 11 * W_p49 14 j + 7 := by
  induction j with
  | zero =>
    rw [W_zero_p49]
    exact v7_p49
  | succ j ih =>
    have h := (chain_p49 (6 * j + 6) j ih).2.2.2.2.2
    have e : 6 * (j + 1) + 6 + 1 = 6 * j + 6 + 7 := by ring
    rw [e]
    exact h

theorem a_class_p49 (j : ℕ) :
    a (6 * j + 7) = 10 * rd_p49 (W_p49 14 j) + 7 ∧ a (6 * j + 8) = rd_p49 (W_p49 2 (j + 1)) ∧
    a (6 * j + 9) = 10 * rd_p49 (W_p49 103 j) + 7 ∧ a (6 * j + 10) = rd_p49 (W_p49 14 (j + 1)) ∧
    a (6 * j + 11) = 10 * rd_p49 (W_p49 2 (j + 1)) + 7 ∧
    a (6 * j + 12) = rd_p49 (W_p49 103 (j + 1)) := by
  have h1 : v (6 * j + 7) = 11 * W_p49 14 j + 7 := v_class_p49 j
  obtain ⟨c2, c3, c4, c5, c6, -⟩ := chain_p49 (6 * j + 6) j (v_class_p49 j)
  have h2 : v (6 * j + 8) = W_p49 2 (j + 1) := c2
  have h3 : v (6 * j + 9) = 11 * W_p49 103 j + 7 := c3
  have h4 : v (6 * j + 10) = W_p49 14 (j + 1) := c4
  have h5 : v (6 * j + 11) = 11 * W_p49 2 (j + 1) + 7 := c5
  have h6 : v (6 * j + 12) = W_p49 103 (j + 1) := c6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq_p49, h1, rd7_p49]
    omega
  · rw [a_eq_p49, h2]
  · rw [a_eq_p49, h3, rd7_p49]
    omega
  · rw [a_eq_p49, h4]
  · rw [a_eq_p49, h5, rd7_p49]
    omega
  · rw [a_eq_p49, h6]

theorem rel_p49 (j : ℕ) :
    a (6 * j + 10) = 10 * a (6 * j + 7) + 14 ∧ a (6 * j + 11) = 10 * a (6 * j + 8) + 7 ∧
    a (6 * j + 12) = 10 * a (6 * j + 9) + 14 ∧ a (6 * j + 13) = 10 * a (6 * j + 10) + 7 ∧
    a (6 * j + 14) = 10 * a (6 * j + 11) + 14 ∧ a (6 * j + 15) = 10 * a (6 * j + 12) + 7 := by
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ := a_class_p49 j
  obtain ⟨g7, g8, g9, -, -, -⟩ := a_class_p49 (j + 1)
  have e7 : 6 * (j + 1) + 7 = 6 * j + 13 := by ring
  have e8 : 6 * (j + 1) + 8 = 6 * j + 14 := by ring
  have e9 : 6 * (j + 1) + 9 = 6 * j + 15 := by ring
  rw [e7] at g7
  rw [e8] at g8
  rw [e9] at g9
  have w1 := rd_W_p49 14 j
  have w2 := rd_W_p49 103 j
  have w3 := rd_W_p49 2 (j + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem a0_p49 : a 0 = 0 := by rw [a_eq_p49, v0_p49, rd_zero_p49]
theorem a1_p49 : a 1 = 1 := by rw [a_eq_p49, v1_p49, rd_1_p49]
theorem a2_p49 : a 2 = 2 := by rw [a_eq_p49, v2_p49, rd_2_p49]
theorem a3_p49 : a 3 = 8 := by rw [a_eq_p49, v3_p49, rd_8_p49]
theorem a4_p49 : a 4 = 14 := by rw [a_eq_p49, v4_p49, rd_15_p49]
theorem a5_p49 : a 5 = 27 := by rw [a_eq_p49, v5_p49, rd_29_p49]
theorem a6_p49 : a 6 = 94 := by rw [a_eq_p49, v6_p49, rd_103_p49]

theorem a7_p49 : a 7 = 137 := by
  have h := (a_class_p49 0).1
  rw [W_zero_p49, rd_14_p49] at h
  exact h

theorem a8_p49 : a 8 = 284 := by
  have h := (a_class_p49 0).2.1
  rw [rd_W_p49, W_zero_p49, rd_2_p49] at h
  exact h

theorem a9_p49 : a 9 = 947 := by
  have h := (a_class_p49 0).2.2.1
  rw [W_zero_p49, rd_103_p49] at h
  exact h

theorem E_p49 (k : ℕ) :
    a (2 * k + 8) = 10 * a (2 * k + 5) + 14 ∧ a (2 * k + 9) = 10 * a (2 * k + 6) + 7 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 0 ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 ∨ k = 3 * j + 3 :=
    ⟨(k - 1) / 3, by omega⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rel_p49 j
  rcases hj with rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · show a 8 = 10 * a 5 + 14
      rw [a8_p49, a5_p49]
    · show a 9 = 10 * a 6 + 7
      rw [a9_p49, a6_p49]
  · have e1 : 2 * (3 * j + 1) + 8 = 6 * j + 10 := by ring
    have e2 : 2 * (3 * j + 1) + 5 = 6 * j + 7 := by ring
    have e3 : 2 * (3 * j + 1) + 9 = 6 * j + 11 := by ring
    have e4 : 2 * (3 * j + 1) + 6 = 6 * j + 8 := by ring
    rw [e1, e2, e3, e4]
    exact ⟨r1, r2⟩
  · have e1 : 2 * (3 * j + 2) + 8 = 6 * j + 12 := by ring
    have e2 : 2 * (3 * j + 2) + 5 = 6 * j + 9 := by ring
    have e3 : 2 * (3 * j + 2) + 9 = 6 * j + 13 := by ring
    have e4 : 2 * (3 * j + 2) + 6 = 6 * j + 10 := by ring
    rw [e1, e2, e3, e4]
    exact ⟨r3, r4⟩
  · have e1 : 2 * (3 * j + 3) + 8 = 6 * j + 14 := by ring
    have e2 : 2 * (3 * j + 3) + 5 = 6 * j + 11 := by ring
    have e3 : 2 * (3 * j + 3) + 9 = 6 * j + 15 := by ring
    have e4 : 2 * (3 * j + 3) + 6 = 6 * j + 12 := by ring
    rw [e1, e2, e3, e4]
    exact ⟨r5, r6⟩

theorem rec_big_p49 (m : ℕ) :
    (a (m + 10) : ℤ) = a (m + 8) + 10 * a (m + 7) - 10 * a (m + 5) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 := (E_p49 (k + 1)).1
    have h2 := (E_p49 k).1
    have e1 : 2 * (k + 1) + 8 = 2 * k + 10 := by ring
    have e2 : 2 * (k + 1) + 5 = 2 * k + 7 := by ring
    rw [e1, e2] at h1
    omega
  · have h1 := (E_p49 (k + 1)).2
    have h2 := (E_p49 k).2
    have e1 : 2 * (k + 1) + 9 = 2 * k + 1 + 10 := by ring
    have e2 : 2 * (k + 1) + 6 = 2 * k + 1 + 7 := by ring
    have e3 : 2 * k + 9 = 2 * k + 1 + 8 := by ring
    have e4 : 2 * k + 6 = 2 * k + 1 + 5 := by ring
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    omega

end A053697Corrected

open OMA.S_oeis_a053697 A053697Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a053697.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 2 = m + 8 := by omega
    have e2 : m + 10 - 3 = m + 7 := by omega
    have e3 : m + 10 - 5 = m + 5 := by omega
    rw [e1, e2, e3]
    exact rec_big_p49 m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 + X) * (1 - 10 * X ^ 3) : ℤ⟦X⟧) =
        1 - X ^ 2 - C 10 * X ^ 3 + C 10 * X ^ 5 := by
      rw [← hC 10]
      ring
    have h2 : (X * (1 + 2 * X + 7 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + 10 * X ^ 5 - 10 * X ^ 6
        + 10 * X ^ 8) : ℤ⟦X⟧) =
        X ^ 1 + C 2 * X ^ 2 + C 7 * X ^ 3 + C 2 * X ^ 4 - X ^ 5 + C 10 * X ^ 6 - C 10 * X ^ 7
          + C 10 * X ^ 9 := by
      rw [← hC 2, ← hC 7, ← hC 10]
      ring
    rw [h1, h2, mul_add, mul_sub, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 10) (X ^ 3),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 10) (X ^ 5)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;>
        simp [a0_p49, a1_p49, a2_p49, a3_p49, a4_p49, a5_p49, a6_p49, a7_p49, a8_p49, a9_p49]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have e1 : m + 10 - 2 = m + 8 := by omega
      have e2 : m + 10 - 3 = m + 7 := by omega
      have e3 : m + 10 - 5 = m + 5 := by omega
      simp only [e1, e2, e3]
      have hr := rec_big_p49 m
      have p2 : 2 ≤ m + 10 := by omega
      have p3 : 3 ≤ m + 10 := by omega
      have p5 : 5 ≤ m + 10 := by omega
      have q1 : ¬ (m + 10 = 1) := by omega
      have q5 : ¬ (m + 10 = 5) := by omega
      have r8 : ¬ (m + 8 = 0) := by omega
      have r7 : ¬ (m + 7 = 0) := by omega
      have p4 : 4 ≤ m + 10 := by omega
      have p6 : 6 ≤ m + 10 := by omega
      have p7 : 7 ≤ m + 10 := by omega
      have p9 : 9 ≤ m + 10 := by omega
      have s4 : ¬ (m + 10 - 4 = 0) := by omega
      have s6 : ¬ (m + 10 - 6 = 0) := by omega
      have s7 : ¬ (m + 10 - 7 = 0) := by omega
      have s9 : ¬ (m + 10 - 9 = 0) := by omega
      simp only [if_pos p2, if_pos p3, if_pos p5, if_neg q1, if_neg q5, if_neg r8, if_neg r7,
        if_pos p4, if_pos p6, if_pos p7, if_pos p9, if_neg s4, if_neg s6, if_neg s7, if_neg s9]
      linarith

