import OMAStatements.S_oeis_a026377

import Mathlib

/-!
# OEIS A026377: Mathar's recurrence with the terms indexed from 0

a(n) = [x^(n-2)](1+3x+x^2)^n; the recurrence follows from the differential relation of the trinomial powers.
-/

namespace A026377Corrected
open OMA.S_oeis_a026377

def cc : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | (n + 1), k => cc n k + 3 * cc n (k - 1) + cc n (k - 2)

theorem cc_succ (n : ℕ) (k k1 k2 : ℤ) (h1 : k1 = k - 1) (h2 : k2 = k - 2) :
    cc (n + 1) k = cc n k + 3 * cc n k1 + cc n k2 := by
  subst h1; subst h2; rw [cc]

theorem cc_neg : ∀ (n : ℕ) (k : ℤ), k < 0 → cc n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; rw [cc, if_neg]; omega
  | succ n ih =>
    intro k hk
    rw [cc_succ n k (k - 1) (k - 2) rfl rfl, ih k hk, ih (k - 1) (by omega), ih (k - 2) (by omega)]
    norm_num

theorem cc_zero : ∀ n : ℕ, cc n 0 = 1 := by
  intro n
  induction n with
  | zero => simp [cc]
  | succ n ih =>
    rw [cc_succ n 0 (-1) (-2) (by ring) (by ring), ih, cc_neg n (-1) (by omega), cc_neg n (-2) (by omega)]
    norm_num

theorem cc_big : ∀ (n : ℕ) (k : ℤ), 2 * (n : ℤ) < k → cc n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; rw [cc, if_neg]; push_cast at hk; omega
  | succ n ih =>
    intro k hk
    push_cast at hk
    rw [cc_succ n k (k - 1) (k - 2) rfl rfl, ih k (by omega), ih (k - 1) (by omega), ih (k - 2) (by omega)]
    norm_num

theorem cc_top : ∀ n : ℕ, cc n (2 * (n : ℤ)) = 1 := by
  intro n
  induction n with
  | zero => simp [cc]
  | succ n ih =>
    rw [cc_succ n (2 * ((n + 1 : ℕ) : ℤ)) (2 * (n : ℤ) + 1) (2 * (n : ℤ)) (by push_cast; ring) (by push_cast; ring),
      ih, cc_big n (2 * ((n + 1 : ℕ) : ℤ)) (by push_cast; omega), cc_big n (2 * (n : ℤ) + 1) (by omega)]
    norm_num

theorem T_zero_right : ∀ m : ℕ, T m 0 = 1 := by
  intro m
  rcases m with _ | _ | m
  · simp [T]
  · simp [T]
  · rw [T]; simp

theorem T_top (m : ℕ) : T (m + 2) (m + 2) = 1 := by rw [T]; simp

theorem T_big (m k : ℕ) (h : m + 2 < k) : T (m + 2) k = 0 := by
  rw [T, if_neg (show ¬ (k = 0 ∨ k = m + 2) by omega), if_pos h]

theorem T_ev (m j : ℕ) (hm : m % 2 = 0) (hj : j < m + 1) :
    T (m + 2) (j + 1) = T (m + 1) j + T (m + 1) (j + 1) + T m j := by
  rw [T, if_neg (show ¬ (j + 1 = 0 ∨ j + 1 = m + 2) by omega), if_neg (show ¬ (m + 2 < j + 1) by omega),
    if_neg (show ¬ (m % 2 = 1) by omega)] <;> simp

theorem T_od (m j : ℕ) (hm : m % 2 = 1) (hj : j < m + 1) :
    T (m + 2) (j + 1) = T (m + 1) j + T (m + 1) (j + 1) := by
  rw [T, if_neg (show ¬ (j + 1 = 0 ∨ j + 1 = m + 2) by omega), if_neg (show ¬ (m + 2 < j + 1) by omega),
    if_pos hm] <;> simp

theorem link : ∀ (n k : ℕ) (z z1 : ℤ), z = (k : ℤ) → z1 = z - 1 →
    (T (2 * n) k : ℤ) = cc n z ∧ (T (2 * n + 1) k : ℤ) = cc n z + cc n z1 := by
  intro n
  induction n with
  | zero =>
    intro k z z1 hz hz1
    subst hz; subst hz1
    by_cases hk0 : k = 0
    · subst hk0; constructor <;> simp [T, cc]
    by_cases hk1 : k = 1
    · subst hk1; constructor <;> simp [T, cc]
    have h2 : ¬ (k ≤ 1) := by omega
    constructor <;> simp [T, cc, hk0, hk1, h2, sub_eq_zero]
  | succ n ih =>
    have ev : ∀ (k : ℕ) (z : ℤ), z = (k : ℤ) → (T (2 * n + 2) k : ℤ) = cc (n + 1) z := by
      intro k z hz
      subst hz
      by_cases h0 : k = 0
      · subst h0
        rw [T_zero_right, Nat.cast_zero, cc_zero] <;> norm_num
      by_cases h1 : k = 2 * n + 2
      · subst h1
        have e : ((2 * n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [T_top, e, cc_top] <;> norm_num
      by_cases h2 : 2 * n + 2 < k
      · rw [T_big (2 * n) k h2, cc_big (n + 1) (k : ℤ) (by push_cast; omega)] <;> norm_num
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨e1, e2⟩ := ih j (j : ℤ) ((j : ℤ) - 1) rfl rfl
        obtain ⟨-, e3⟩ := ih (j + 1) ((j : ℤ) + 1) (j : ℤ) (by push_cast; ring) (by ring)
        rw [T_ev (2 * n) j (by omega) (by omega),
          cc_succ n ((j + 1 : ℕ) : ℤ) (j : ℤ) ((j : ℤ) - 1) (by push_cast; ring) (by push_cast; ring),
          show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring]
        push_cast
        linarith
    intro k z z1 hz hz1
    subst hz; subst hz1
    constructor
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring]
      exact ev k _ rfl
    · rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
      by_cases h0 : k = 0
      · subst h0
        rw [T_zero_right, Nat.cast_zero, show (0 : ℤ) - 1 = -1 by norm_num, cc_zero,
          cc_neg (n + 1) (-1) (by omega)] <;> norm_num
      by_cases h1 : k = 2 * n + 1 + 2
      · subst h1
        have c1 := cc_big (n + 1) ((2 * n + 1 + 2 : ℕ) : ℤ) (by push_cast; omega)
        have e : ((2 * n + 1 + 2 : ℕ) : ℤ) - 1 = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [T_top, e, c1, cc_top] <;> norm_num
      by_cases h2 : 2 * n + 1 + 2 < k
      · rw [T_big (2 * n + 1) k h2, cc_big (n + 1) (k : ℤ) (by push_cast; omega),
          cc_big (n + 1) ((k : ℤ) - 1) (by push_cast; omega)] <;> norm_num
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [T_od (2 * n + 1) j (by omega) (by omega), show 2 * n + 1 + 1 = 2 * n + 2 by ring]
        have e1 := ev j (j : ℤ) rfl
        have e2 := ev (j + 1) ((j : ℤ) + 1) (by push_cast; ring)
        rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring,
          show (j : ℤ) + 1 - 1 = (j : ℤ) by ring]
        push_cast
        linarith

theorem rel : ∀ (n : ℕ) (k k1 k2 : ℤ), k1 = k + 1 → k2 = k + 2 →
    (k + 2) * cc n k2 + 3 * (k + 1 - n) * cc n k1 + (k - 2 * n) * cc n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k k1 k2 h1 h2
    subst h1; subst h2
    simp only [cc]
    split_ifs <;> push_cast <;> linarith
  | succ n ih =>
    intro k k1 k2 h1 h2
    subst h1; subst h2
    have r1 := ih k (k + 1) (k + 2) rfl rfl
    have r2 := ih (k - 1) k (k + 1) (by ring) (by ring)
    have r3 := ih (k - 2) (k - 1) k (by ring) (by ring)
    rw [cc_succ n (k + 2) (k + 1) k (by ring) (by ring), cc_succ n (k + 1) k (k - 1) (by ring) (by ring),
      cc_succ n k (k - 1) (k - 2) rfl rfl]
    push_cast
    linear_combination r1 + 3 * r2 + r3

end A026377Corrected

open OMA.S_oeis_a026377 A026377Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a026377.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have ha2 : a (m + 2 + 2) = T (2 * (m + 2 + 1 + 1)) (m + 2) := by unfold a; congr 1
  have ha1 : a (m + 2 + 1) = T (2 * (m + 2 + 1)) (m + 1) := by unfold a; congr 1
  have ha0 : a (m + 2) = T (2 * (m + 2)) m := by unfold a; congr 1
  have l2 := (link (m + 2 + 1 + 1) (m + 2) ((m : ℤ) + 2) ((m : ℤ) + 1) (by push_cast; ring) (by ring)).1
  have l1 := (link (m + 2 + 1) (m + 1) ((m : ℤ) + 1) (m : ℤ) (by push_cast; ring) (by ring)).1
  have l0 := (link (m + 2) m (m : ℤ) ((m : ℤ) - 1) rfl rfl).1
  have s1 := cc_succ (m + 2 + 1) ((m : ℤ) + 2) ((m : ℤ) + 1) (m : ℤ) (by ring) (by ring)
  have s2 := cc_succ (m + 2) ((m : ℤ) + 2) ((m : ℤ) + 1) (m : ℤ) (by ring) (by ring)
  have s3 := cc_succ (m + 2) ((m : ℤ) + 1) (m : ℤ) ((m : ℤ) - 1) (by ring) (by ring)
  have s4 := cc_succ (m + 2) (m : ℤ) ((m : ℤ) - 1) ((m : ℤ) - 2) (by ring) (by ring)
  have R1 := rel (m + 2) (m : ℤ) ((m : ℤ) + 1) ((m : ℤ) + 2) rfl rfl
  have R2 := rel (m + 2) ((m : ℤ) - 1) (m : ℤ) ((m : ℤ) + 1) (by ring) (by ring)
  have R3 := rel (m + 2) ((m : ℤ) - 2) ((m : ℤ) - 1) (m : ℤ) (by ring) (by ring)
  rw [ha2, ha1, ha0]
  push_cast at R1 R2 R3 ⊢
  linear_combination (((m : ℤ) + 2) * ((m : ℤ) + 6)) * (l2 + s1 + s2 + s4)
    + (3 * (((m : ℤ) + 2) * ((m : ℤ) + 6)) - 3 * ((m : ℤ) + 4) * (2 * (m : ℤ) + 7)) * s3
    - 3 * ((m : ℤ) + 4) * (2 * (m : ℤ) + 7) * l1 + 5 * ((m : ℤ) + 4) * ((m : ℤ) + 3) * l0
    + ((m : ℤ) + 6) * R1 + 6 * R2 - ((m : ℤ) + 2) * R3

