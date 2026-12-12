import OMAStatements.S_oeis_a270088

import Mathlib

/-!
# OEIS A270088 (2D Rule 73 at stage 2^n - 1): the closed form, the recurrence for n > 5 and the g.f.

From stage 4 on the whole plane is uniform (all OFF at even stages, all ON at odd stages), so the count at an odd stage
t >= 5 is (2t + 1)^2.
-/

namespace A270088Corrected
open OMA.S_oeis_a270088 PowerSeries

lemma p58_getD (l : List (List Bool)) (b : Bool) (h : ∀ r ∈ l, ∀ v ∈ r, v = b) (i j : ℕ) :
    (l.getD i []).getD j b = b := by
  have key : ∀ r : List Bool, (∀ v ∈ r, v = b) → r.getD j b = b := by
    intro r hr
    rw [List.getD_eq_getElem?_getD]
    cases hv : r[j]? with
    | none => rfl
    | some v => exact hr v (List.mem_of_getElem? hv)
  apply key
  rw [List.getD_eq_getElem?_getD]
  cases hr : l[i]? with
  | none => intro v hv; simp at hv
  | some r => exact h r (List.mem_of_getElem? hr)

lemma p58_get (t N : ℕ) (b : Bool) (x y : ℤ) :
    getCell t (b, List.replicate N (List.replicate N b)) x y = b := by
  unfold getCell
  split
  · apply p58_getD
    intro r hr v hv
    rw [List.eq_of_mem_replicate hr] at hv
    exact List.eq_of_mem_replicate hv
  · rfl

lemma p58_step (t : ℕ) (b : Bool) :
    stepCfg 73 t (b, List.replicate (2 * t + 1) (List.replicate (2 * t + 1) b)) =
      (applyRule 73 b b b b b, List.replicate (2 * (t + 1) + 1)
        (List.replicate (2 * (t + 1) + 1) (applyRule 73 b b b b b))) := by
  simp only [stepCfg, p58_get, List.map_const']
  simp

lemma p58_succ (t : ℕ) : stageCfg 73 (t + 1) = stepCfg 73 t (stageCfg 73 t) := rfl

lemma p58_four :
    stageCfg 73 4 = (false, List.replicate (2 * 4 + 1) (List.replicate (2 * 4 + 1) false)) := by
  decide +kernel

lemma p58_rf : applyRule 73 false false false false false = true := by decide

lemma p58_rt : applyRule 73 true true true true true = false := by decide

lemma p58_uni (k : ℕ) :
    stageCfg 73 (4 + 2 * k) =
      (false, List.replicate (2 * (4 + 2 * k) + 1) (List.replicate (2 * (4 + 2 * k) + 1) false)) ∧
    stageCfg 73 (5 + 2 * k) =
      (true, List.replicate (2 * (5 + 2 * k) + 1) (List.replicate (2 * (5 + 2 * k) + 1) true)) := by
  have hO : ∀ j : ℕ, stageCfg 73 (4 + 2 * j) =
      (false, List.replicate (2 * (4 + 2 * j) + 1) (List.replicate (2 * (4 + 2 * j) + 1) false)) →
      stageCfg 73 (5 + 2 * j) =
      (true, List.replicate (2 * (5 + 2 * j) + 1) (List.replicate (2 * (5 + 2 * j) + 1) true)) := by
    intro j h
    rw [show 5 + 2 * j = 4 + 2 * j + 1 by ring, p58_succ, h, p58_step, p58_rf]
  induction k with
  | zero => exact ⟨p58_four, hO 0 p58_four⟩
  | succ k ih =>
    have hE : stageCfg 73 (4 + 2 * (k + 1)) = (false, List.replicate (2 * (4 + 2 * (k + 1)) + 1)
        (List.replicate (2 * (4 + 2 * (k + 1)) + 1) false)) := by
      rw [show 4 + 2 * (k + 1) = 5 + 2 * k + 1 by ring, p58_succ, ih.2, p58_step, p58_rt]
    exact ⟨hE, hO (k + 1) hE⟩

lemma p58_cnt (k : ℕ) : countOn 73 (5 + 2 * k) = (2 * (5 + 2 * k) + 1) ^ 2 := by
  rw [countOn, (p58_uni k).2]
  simp only [List.map_replicate, List.count_replicate_self, List.sum_replicate, smul_eq_mul]
  ring

lemma p58_a0 : a 0 = 1 := by decide +kernel

lemma p58_a1 : a 1 = 4 := by decide +kernel

lemma p58_a2 : a 2 = 40 := by decide +kernel

lemma p58_cf (m : ℕ) : (a (m + 3) : ℤ) = 4 * 4 ^ (m + 3) - 4 * 2 ^ (m + 3) + 1 := by
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have e : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  obtain ⟨k, hk⟩ : ∃ k, k = 4 * 2 ^ m - 3 := ⟨_, rfl⟩
  have ht : 2 ^ (m + 3) - 1 = 5 + 2 * k := by omega
  have e2 : (2 : ℕ) ^ (m + 3) = 2 * k + 6 := by omega
  have e3 : (2 : ℤ) ^ (m + 3) = 2 * (k : ℤ) + 6 := by exact_mod_cast e2
  have h4 : (4 : ℤ) ^ (m + 3) = (2 ^ (m + 3)) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  unfold a
  rw [ht, p58_cnt, h4, e3]
  push_cast
  ring

lemma p58_rec (m : ℕ) :
    (a (m + 6) : ℤ) = 7 * a (m + 5) - 14 * a (m + 4) + 8 * a (m + 3) := by
  rw [p58_cf (m + 3), p58_cf (m + 2), p58_cf (m + 1), p58_cf m]
  ring

lemma p58_z0 : (a 0 : ℤ) = 1 := by rw [p58_a0]; norm_num

lemma p58_z1 : (a 1 : ℤ) = 4 := by rw [p58_a1]; norm_num

lemma p58_z2 : (a 2 : ℤ) = 40 := by rw [p58_a2]; norm_num

lemma p58_a3 : (a 3 : ℤ) = 225 := by rw [p58_cf 0]; norm_num

lemma p58_a4 : (a 4 : ℤ) = 961 := by rw [p58_cf 1]; norm_num

lemma p58_a5 : (a 5 : ℤ) = 3969 := by rw [p58_cf 2]; norm_num

end A270088Corrected

open OMA.S_oeis_a270088 A270088Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270088.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact p58_cf m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 1 = m + 5 := by omega
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e3 : m + 6 - 3 = m + 3 := by omega
    rw [e1, e2, e3]
    exact p58_rec m
  · have hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℤ⟦X⟧) = C (OfNat.ofNat c) :=
      fun c _ => (map_ofNat C c).symm
    have h1 : ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : ℤ⟦X⟧) =
        1 - C 7 * X ^ 1 + C 14 * X ^ 2 - C 8 * X ^ 3 := by
      rw [← hC 7, ← hC 14, ← hC 8]
      ring
    have h2 : (1 - 3 * X + 26 * X ^ 2 - 7 * X ^ 3 - 86 * X ^ 4 + 72 * X ^ 5 : ℤ⟦X⟧) =
        1 - C 3 * X ^ 1 + C 26 * X ^ 2 - C 7 * X ^ 3 - C 86 * X ^ 4 + C 72 * X ^ 5 := by
      rw [← hC 3, ← hC 26, ← hC 7, ← hC 86, ← hC 72]
      ring
    rw [h1, h2, mul_sub, mul_add, mul_sub, mul_one,
      mul_left_comm (mk fun n => (a n : ℤ)) (C 7) (X ^ 1),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 14) (X ^ 2),
      mul_left_comm (mk fun n => (a n : ℤ)) (C 8) (X ^ 3)]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_C, coeff_X_pow,
      coeff_mk]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n
      · simp only [p58_z0]
        norm_num
      · simp only [show (1 : ℕ) - 1 = 0 from rfl, p58_z1, p58_z0]
        norm_num
      · simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, p58_z2, p58_z1,
          p58_z0]
        norm_num
      · simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
          show (3 : ℕ) - 3 = 0 from rfl, p58_a3, p58_z2, p58_z1, p58_z0]
        norm_num
      · simp only [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl,
          show (4 : ℕ) - 3 = 1 from rfl, p58_a4, p58_a3, p58_z2, p58_z1]
        norm_num
      · simp only [show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl,
          show (5 : ℕ) - 3 = 2 from rfl, p58_a5, p58_a4, p58_a3, p58_z2]
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e1 : m + 6 - 1 = m + 5 := by omega
      have e2 : m + 6 - 2 = m + 4 := by omega
      have e3 : m + 6 - 3 = m + 3 := by omega
      simp only [e1, e2, e3]
      have hr := p58_rec m
      simp
      linarith

