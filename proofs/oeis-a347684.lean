import OMAStatements.S_oeis_a347684

import Mathlib

/-!
# OEIS A347684: Sloane's identity for rows n >= 2

The reduced inverses of j*n+i modulo n and of n modulo j*n+i are linear in j, with a choice that does not depend on j.
-/

namespace A347684Corrected
open OMA.S_oeis_a347684


/-- A residue `r < v` with `u * r = 1 (mod v)` is the value of `invMod u v`
(such a residue is unique, so it is the least one). -/
lemma p5_invMod_eq (u v r : ℕ) (hr : r < v) (h : u * r % v = 1 % v) : invMod u v = r := by
  have key : (List.range v).find? (fun r => u * r % v == 1 % v) = some r := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using h, by simpa using hr, ?_⟩
    intro j hj
    have hne : ¬ (u * j % v = 1 % v) := by
      intro hj2
      have h1 : j % v = r % v := by
        have e1 : (j * (u * r)) % v = j % v := by
          rw [Nat.mul_mod, h, ← Nat.mul_mod, mul_one]
        have e2 : (r * (u * j)) % v = r % v := by
          rw [Nat.mul_mod, hj2, ← Nat.mul_mod, mul_one]
        have e3 : j * (u * r) = r * (u * j) := by ring
        rw [← e1, e3, e2]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr] at h1
      omega
    simpa using hne
  unfold invMod
  rw [key]
  rfl

/-- If `k * b = n * m + 1` then the inverse of `n` modulo `k` is `k - m`. -/
lemma p5_inv2 (n k b m : ℕ) (hb : b ≤ n) (hm : 1 ≤ m) (hmk : m ≤ k) (h : k * b = n * m + 1) :
    invMod n k = k - m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  apply p5_invMod_eq
  · omega
  · rw [Nat.add_sub_cancel_left]
    have e : (b + b') * r = (m + r) * b' + 1 := by nlinarith [h]
    rw [e, Nat.mul_add_mod]

/-- Row `n` of the array along the residue class of `i`: the value is linear in `j`. Here `b` is the
inverse of `i` modulo `n` and `c = (i * b - 1) / n`. -/
lemma p5_row (n i b c : ℕ) (hn : 2 ≤ n) (hi : 1 ≤ i) (hb : b < n) (hbc : i * b = n * c + 1) (j : ℕ) :
    f n (j * n + i) = 2 * n * j * (if 2 * b ≤ n then b else n - b) +
      (if 2 * b ≤ n then n * c + i * b else n * (i - c) + i * (n - b)) := by
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hbc
    · exact h
  have hci : c < i := by
    by_contra h
    have h1 := Nat.mul_le_mul_left i (show b + 1 ≤ n by omega)
    have h2 := Nat.mul_le_mul_left n (show i ≤ c by omega)
    nlinarith
  have hjb := Nat.mul_le_mul_left j hb.le
  have hsub : j * (n - b) + j * b = j * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hb.le]
  have hkm : (j * n + i) * b = n * (j * b + c) + 1 := by
    have e : (j * n + i) * b = j * n * b + i * b := by ring
    rw [e, hbc]; ring
  have hcop : Nat.gcd n (j * n + i) = 1 := by
    have h1 : Nat.Coprime (j * n + i) n := Nat.coprime_of_mul_modEq_one b (by
      show (j * n + i) * b % n = 1 % n
      rw [hkm, Nat.mul_add_mod])
    exact h1.symm
  have hinv1 : invMod (j * n + i) n = b := p5_invMod_eq _ _ _ hb (by rw [hkm, Nat.mul_add_mod])
  have hred1 : redInv (j * n + i) n = if 2 * b ≤ n then b else n - b := by
    unfold redInv; rw [hinv1]; split_ifs <;> omega
  have hred2 : redInv n (j * n + i) = if 2 * b ≤ n then j * b + c else j * (n - b) + (i - c) := by
    rcases Nat.eq_zero_or_pos (j * b + c) with h0 | hpos
    · have hc0 : c = 0 := by omega
      have hjb0 : j * b = 0 := by omega
      have hj0 : j = 0 := by
        rcases Nat.mul_eq_zero.mp hjb0 with h | h
        · exact h
        · omega
      subst hc0; subst hj0
      have hib : i * b = 1 := by omega
      have hi1 : i = 1 := by
        by_contra h
        have := Nat.mul_le_mul (show 2 ≤ i by omega) hb1
        omega
      have hbe : b = 1 := by
        by_contra h
        have := Nat.mul_le_mul hi (show 2 ≤ b by omega)
        omega
      subst hi1; subst hbe
      have hinv0 : invMod n 1 = 0 := p5_invMod_eq n 1 0 (by norm_num) (by simp)
      rw [if_pos (by omega), show 0 * n + 1 = 1 by simp]
      unfold redInv
      rw [hinv0]
      simp
    · have hmk : j * b + c ≤ j * n + i := by omega
      have hinv2 := p5_inv2 n (j * n + i) b (j * b + c) hb.le hpos hmk hkm
      unfold redInv
      rw [hinv2]
      by_cases h : 2 * b ≤ n
      · have h2c : 2 * c < i := by
          have e1 := Nat.mul_le_mul_left i h
          by_contra hh
          have e2 := Nat.mul_le_mul_left n (show i ≤ 2 * c by omega)
          nlinarith
        have e3 : 2 * (j * b) ≤ j * n := by nlinarith [Nat.mul_le_mul_left j h]
        rw [if_pos h, if_pos (by omega)]
        omega
      · have h2c : i ≤ 2 * c := by
          have e1 := Nat.mul_le_mul_left i (show n + 1 ≤ 2 * b by omega)
          by_contra hh
          have e2 := Nat.mul_le_mul_left n (show 2 * c + 1 ≤ i by omega)
          nlinarith
        have e3 : j * n ≤ 2 * (j * b) := by nlinarith [Nat.mul_le_mul_left j (show n ≤ 2 * b by omega)]
        rw [if_neg h, if_neg (by omega)]
        omega
  unfold f
  rw [if_pos hcop, hred1, hred2]
  by_cases h : 2 * b ≤ n
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

/-- The claimed identity follows as soon as the row is linear in `j`. -/
lemma p5_fin (n i B C0 : ℕ) (hn : 2 ≤ n) (F : ∀ j, f n (j * n + i) = 2 * n * j * B + C0) (j : ℕ) :
    (A347684 n (j * n + i) : ℤ) = A347683 n i + 2 * n * j * A347687 n i := by
  have F0 := F 0
  rw [show 0 * n + i = i by ring] at F0
  have F1 := F 1
  rw [show 1 * n + i = n + i by ring] at F1
  have hA : A347687 n i = B := by
    unfold A347687 A347684
    rw [F0, F1]
    have e : ((2 * n * 1 * B + C0 : ℕ) : ℤ) - ((2 * n * 0 * B + C0 : ℕ) : ℤ) = (B : ℤ) * (2 * n) := by
      push_cast; ring
    rw [e]
    exact Int.mul_ediv_cancel _ (by omega)
  rw [hA]
  unfold A347684 A347683
  rw [F j, F0]
  push_cast
  ring

end A347684Corrected

open OMA.S_oeis_a347684 A347684Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a347684.main := by
  intro n j i hn hi hin
  by_cases hg : Nat.gcd n i = 1
  · have hg' : Nat.Coprime i n := Nat.Coprime.symm hg
    obtain ⟨b, hb, hb1⟩ := Nat.exists_mul_mod_eq_one_of_coprime hg' (by omega)
    have hbc : i * b = n * (i * b / n) + 1 := by
      have h := Nat.div_add_mod (i * b) n
      rw [hb1] at h
      omega
    exact p5_fin n i _ _ hn (p5_row n i b (i * b / n) hn hi hb hbc) j
  · have F : ∀ j, f n (j * n + i) = 2 * n * j * 0 + 0 := by
      intro j
      have hg2 : Nat.gcd n (j * n + i) = Nat.gcd n i := by
        rw [Nat.add_comm]; exact Nat.gcd_add_mul_right_right n i j
      unfold f
      rw [if_neg (by rw [hg2]; exact hg)]
      simp
    exact p5_fin n i 0 0 hn F j

