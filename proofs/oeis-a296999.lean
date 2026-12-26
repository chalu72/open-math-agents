import OMAStatements.S_oeis_a296999

import Mathlib

/-!
# A296999 (classes of admissible 4-point placements on the n × n grid): Barker's g.f. and recurrence

The proof shows that the count `a n` equals the closed form of the entry, `p386_cf n`, for every n, and that the
closed form satisfies the g.f. identity and the recurrence.

1. Closed form (`p386_main_cf`). `p386_cf` is a quasi-polynomial of period 12. The recurrence is checked on each
   class modulo 12; the g.f. identity is checked coefficient by coefficient (24 initial values, then the
   recurrence).
2. Orbit counting (`p386_burnside_a`). The eight maps form a group (table on `Fin 8`) that acts on the admissible
   4-sets, so 8 · (number of classes) is the sum of the eight fixed-set counts; conjugate maps fix equally many
   sets. The Burnside argument and the eight counts were given by ckpxgfnksd-max in issue 233693.
3. Sets invariant under an involution (`p386_J`, `p386_J_card`, `p386_split`) are unions of m fixed points and
   k two-cycles; invariant 4-sets have (m, k) = (4, 0), (2, 1) or (0, 2).
4. Fixed-set counts: quarter turns `p386_C1` (n² div 4, every 4-cycle is admissible); diagonal reflections
   `p386_C4` (all invariant sets are admissible); half turn `p386_C2` (the bad sets lie on the central row and
   column, at distances x and 3x from the centre); axis reflections `p386_C5_even`, `p386_C5_odd_of`.
5. Identity count `p386_C0` and the middle-row count `p386_R2`. Call a point of a 4-set S removable if the other
   three form a 3-term progression on a row or column, and let c(S) be the number of removable points. S is not
   admissible iff c(S) ≥ 1 (`p386_bad_iff`); c(S) ≤ 2 (`p386_g2`); c(S) = 2 iff S is four points of one line with
   sorted gaps (e, e, e), (2e, e, e) or (e, e, 2e) (`p386_quad_struct`); double counting of pairs (S, removable
   point) against (progression, outside point) (`p386_dc`) then gives the number of non-admissible sets. Here
   `p386_S d n` is the sum over h ≥ 1 of max(n − d·h, 0).
6. Assembly (`p386_assembly`, `p386_bridge`): the eight counts add up to 8 · `p386_cf n`, by cases modulo 12.
-/

namespace OeisA296999Corrected
open OMA.S_oeis_a296999 PowerSeries

/-! ### M0, M1: the closed form of the entry satisfies the conjectured g.f. and recurrence -/

/-- The closed form of the entry (the former definition of the sequence). -/
def p386_cf (n : ℕ) : ℚ :=
  ((n : ℚ) ^ 8 - 6 * (n : ℚ) ^ 6 - 12 * (n : ℚ) ^ 5 + 64 * (n : ℚ) ^ 4 + 8 * (n : ℚ) ^ 3 -
      136 * (n : ℚ) ^ 2 +
      (if n % 2 = 1 then 14 * (n : ℚ) ^ 4 - 96 * (n : ℚ) ^ 3 + 162 * (n : ℚ) ^ 2 - 92 * (n : ℚ) + 93
        else 0)) / 192 +
    (if n % 6 = 2 then (n : ℚ) / 6 else 0) + (if n % 4 = 2 then (n : ℚ) / 4 else 0) +
    (if n % 6 = 5 then ((n : ℚ) + 1) / 6 else 0)

/-- The closed form on the class of `j` modulo 12. -/
theorem p386_cf_shift (p j : ℕ) : p386_cf (12 * p + j) =
    ((((12 * p + j : ℕ) : ℚ)) ^ 8 - 6 * (((12 * p + j : ℕ) : ℚ)) ^ 6 -
      12 * (((12 * p + j : ℕ) : ℚ)) ^ 5 + 64 * (((12 * p + j : ℕ) : ℚ)) ^ 4 +
      8 * (((12 * p + j : ℕ) : ℚ)) ^ 3 - 136 * (((12 * p + j : ℕ) : ℚ)) ^ 2 +
      (if j % 2 = 1 then 14 * (((12 * p + j : ℕ) : ℚ)) ^ 4 - 96 * (((12 * p + j : ℕ) : ℚ)) ^ 3 +
        162 * (((12 * p + j : ℕ) : ℚ)) ^ 2 - 92 * (((12 * p + j : ℕ) : ℚ)) + 93 else 0)) / 192 +
    (if j % 6 = 2 then (((12 * p + j : ℕ) : ℚ)) / 6 else 0) +
    (if j % 4 = 2 then (((12 * p + j : ℕ) : ℚ)) / 4 else 0) +
    (if j % 6 = 5 then ((((12 * p + j : ℕ) : ℚ)) + 1) / 6 else 0) := by
  unfold p386_cf
  have e2 : (12 * p + j) % 2 = j % 2 := by omega
  have e6 : (12 * p + j) % 6 = j % 6 := by omega
  have e4 : (12 * p + j) % 4 = j % 4 := by omega
  rw [e2, e6, e4]

theorem p386_rec_0 (p : ℕ) : p386_cf (12 * p + 24) =
    3 * p386_cf (12 * p + 23) - p386_cf (12 * p + 22) - 4 * p386_cf (12 * p + 21) + 4 * p386_cf (12 * p + 20) - 4 * p386_cf (12 * p + 19) + 5 * p386_cf (12 * p + 18) + p386_cf (12 * p + 17) - 5 * p386_cf (12 * p + 16) + 6 * p386_cf (12 * p + 15) - 10 * p386_cf (12 * p + 14) + 8 * p386_cf (12 * p + 13) - 8 * p386_cf (12 * p + 11) + 10 * p386_cf (12 * p + 10) - 6 * p386_cf (12 * p + 9) + 5 * p386_cf (12 * p + 8) - p386_cf (12 * p + 7) - 5 * p386_cf (12 * p + 6) + 4 * p386_cf (12 * p + 5) - 4 * p386_cf (12 * p + 4) + 4 * p386_cf (12 * p + 3) + p386_cf (12 * p + 2) - 3 * p386_cf (12 * p + 1) + p386_cf (12 * p + 0) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_1 (p : ℕ) : p386_cf (12 * p + 25) =
    3 * p386_cf (12 * p + 24) - p386_cf (12 * p + 23) - 4 * p386_cf (12 * p + 22) + 4 * p386_cf (12 * p + 21) - 4 * p386_cf (12 * p + 20) + 5 * p386_cf (12 * p + 19) + p386_cf (12 * p + 18) - 5 * p386_cf (12 * p + 17) + 6 * p386_cf (12 * p + 16) - 10 * p386_cf (12 * p + 15) + 8 * p386_cf (12 * p + 14) - 8 * p386_cf (12 * p + 12) + 10 * p386_cf (12 * p + 11) - 6 * p386_cf (12 * p + 10) + 5 * p386_cf (12 * p + 9) - p386_cf (12 * p + 8) - 5 * p386_cf (12 * p + 7) + 4 * p386_cf (12 * p + 6) - 4 * p386_cf (12 * p + 5) + 4 * p386_cf (12 * p + 4) + p386_cf (12 * p + 3) - 3 * p386_cf (12 * p + 2) + p386_cf (12 * p + 1) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_2 (p : ℕ) : p386_cf (12 * p + 26) =
    3 * p386_cf (12 * p + 25) - p386_cf (12 * p + 24) - 4 * p386_cf (12 * p + 23) + 4 * p386_cf (12 * p + 22) - 4 * p386_cf (12 * p + 21) + 5 * p386_cf (12 * p + 20) + p386_cf (12 * p + 19) - 5 * p386_cf (12 * p + 18) + 6 * p386_cf (12 * p + 17) - 10 * p386_cf (12 * p + 16) + 8 * p386_cf (12 * p + 15) - 8 * p386_cf (12 * p + 13) + 10 * p386_cf (12 * p + 12) - 6 * p386_cf (12 * p + 11) + 5 * p386_cf (12 * p + 10) - p386_cf (12 * p + 9) - 5 * p386_cf (12 * p + 8) + 4 * p386_cf (12 * p + 7) - 4 * p386_cf (12 * p + 6) + 4 * p386_cf (12 * p + 5) + p386_cf (12 * p + 4) - 3 * p386_cf (12 * p + 3) + p386_cf (12 * p + 2) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_3 (p : ℕ) : p386_cf (12 * p + 27) =
    3 * p386_cf (12 * p + 26) - p386_cf (12 * p + 25) - 4 * p386_cf (12 * p + 24) + 4 * p386_cf (12 * p + 23) - 4 * p386_cf (12 * p + 22) + 5 * p386_cf (12 * p + 21) + p386_cf (12 * p + 20) - 5 * p386_cf (12 * p + 19) + 6 * p386_cf (12 * p + 18) - 10 * p386_cf (12 * p + 17) + 8 * p386_cf (12 * p + 16) - 8 * p386_cf (12 * p + 14) + 10 * p386_cf (12 * p + 13) - 6 * p386_cf (12 * p + 12) + 5 * p386_cf (12 * p + 11) - p386_cf (12 * p + 10) - 5 * p386_cf (12 * p + 9) + 4 * p386_cf (12 * p + 8) - 4 * p386_cf (12 * p + 7) + 4 * p386_cf (12 * p + 6) + p386_cf (12 * p + 5) - 3 * p386_cf (12 * p + 4) + p386_cf (12 * p + 3) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_4 (p : ℕ) : p386_cf (12 * p + 28) =
    3 * p386_cf (12 * p + 27) - p386_cf (12 * p + 26) - 4 * p386_cf (12 * p + 25) + 4 * p386_cf (12 * p + 24) - 4 * p386_cf (12 * p + 23) + 5 * p386_cf (12 * p + 22) + p386_cf (12 * p + 21) - 5 * p386_cf (12 * p + 20) + 6 * p386_cf (12 * p + 19) - 10 * p386_cf (12 * p + 18) + 8 * p386_cf (12 * p + 17) - 8 * p386_cf (12 * p + 15) + 10 * p386_cf (12 * p + 14) - 6 * p386_cf (12 * p + 13) + 5 * p386_cf (12 * p + 12) - p386_cf (12 * p + 11) - 5 * p386_cf (12 * p + 10) + 4 * p386_cf (12 * p + 9) - 4 * p386_cf (12 * p + 8) + 4 * p386_cf (12 * p + 7) + p386_cf (12 * p + 6) - 3 * p386_cf (12 * p + 5) + p386_cf (12 * p + 4) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_5 (p : ℕ) : p386_cf (12 * p + 29) =
    3 * p386_cf (12 * p + 28) - p386_cf (12 * p + 27) - 4 * p386_cf (12 * p + 26) + 4 * p386_cf (12 * p + 25) - 4 * p386_cf (12 * p + 24) + 5 * p386_cf (12 * p + 23) + p386_cf (12 * p + 22) - 5 * p386_cf (12 * p + 21) + 6 * p386_cf (12 * p + 20) - 10 * p386_cf (12 * p + 19) + 8 * p386_cf (12 * p + 18) - 8 * p386_cf (12 * p + 16) + 10 * p386_cf (12 * p + 15) - 6 * p386_cf (12 * p + 14) + 5 * p386_cf (12 * p + 13) - p386_cf (12 * p + 12) - 5 * p386_cf (12 * p + 11) + 4 * p386_cf (12 * p + 10) - 4 * p386_cf (12 * p + 9) + 4 * p386_cf (12 * p + 8) + p386_cf (12 * p + 7) - 3 * p386_cf (12 * p + 6) + p386_cf (12 * p + 5) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_6 (p : ℕ) : p386_cf (12 * p + 30) =
    3 * p386_cf (12 * p + 29) - p386_cf (12 * p + 28) - 4 * p386_cf (12 * p + 27) + 4 * p386_cf (12 * p + 26) - 4 * p386_cf (12 * p + 25) + 5 * p386_cf (12 * p + 24) + p386_cf (12 * p + 23) - 5 * p386_cf (12 * p + 22) + 6 * p386_cf (12 * p + 21) - 10 * p386_cf (12 * p + 20) + 8 * p386_cf (12 * p + 19) - 8 * p386_cf (12 * p + 17) + 10 * p386_cf (12 * p + 16) - 6 * p386_cf (12 * p + 15) + 5 * p386_cf (12 * p + 14) - p386_cf (12 * p + 13) - 5 * p386_cf (12 * p + 12) + 4 * p386_cf (12 * p + 11) - 4 * p386_cf (12 * p + 10) + 4 * p386_cf (12 * p + 9) + p386_cf (12 * p + 8) - 3 * p386_cf (12 * p + 7) + p386_cf (12 * p + 6) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_7 (p : ℕ) : p386_cf (12 * p + 31) =
    3 * p386_cf (12 * p + 30) - p386_cf (12 * p + 29) - 4 * p386_cf (12 * p + 28) + 4 * p386_cf (12 * p + 27) - 4 * p386_cf (12 * p + 26) + 5 * p386_cf (12 * p + 25) + p386_cf (12 * p + 24) - 5 * p386_cf (12 * p + 23) + 6 * p386_cf (12 * p + 22) - 10 * p386_cf (12 * p + 21) + 8 * p386_cf (12 * p + 20) - 8 * p386_cf (12 * p + 18) + 10 * p386_cf (12 * p + 17) - 6 * p386_cf (12 * p + 16) + 5 * p386_cf (12 * p + 15) - p386_cf (12 * p + 14) - 5 * p386_cf (12 * p + 13) + 4 * p386_cf (12 * p + 12) - 4 * p386_cf (12 * p + 11) + 4 * p386_cf (12 * p + 10) + p386_cf (12 * p + 9) - 3 * p386_cf (12 * p + 8) + p386_cf (12 * p + 7) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_8 (p : ℕ) : p386_cf (12 * p + 32) =
    3 * p386_cf (12 * p + 31) - p386_cf (12 * p + 30) - 4 * p386_cf (12 * p + 29) + 4 * p386_cf (12 * p + 28) - 4 * p386_cf (12 * p + 27) + 5 * p386_cf (12 * p + 26) + p386_cf (12 * p + 25) - 5 * p386_cf (12 * p + 24) + 6 * p386_cf (12 * p + 23) - 10 * p386_cf (12 * p + 22) + 8 * p386_cf (12 * p + 21) - 8 * p386_cf (12 * p + 19) + 10 * p386_cf (12 * p + 18) - 6 * p386_cf (12 * p + 17) + 5 * p386_cf (12 * p + 16) - p386_cf (12 * p + 15) - 5 * p386_cf (12 * p + 14) + 4 * p386_cf (12 * p + 13) - 4 * p386_cf (12 * p + 12) + 4 * p386_cf (12 * p + 11) + p386_cf (12 * p + 10) - 3 * p386_cf (12 * p + 9) + p386_cf (12 * p + 8) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_9 (p : ℕ) : p386_cf (12 * p + 33) =
    3 * p386_cf (12 * p + 32) - p386_cf (12 * p + 31) - 4 * p386_cf (12 * p + 30) + 4 * p386_cf (12 * p + 29) - 4 * p386_cf (12 * p + 28) + 5 * p386_cf (12 * p + 27) + p386_cf (12 * p + 26) - 5 * p386_cf (12 * p + 25) + 6 * p386_cf (12 * p + 24) - 10 * p386_cf (12 * p + 23) + 8 * p386_cf (12 * p + 22) - 8 * p386_cf (12 * p + 20) + 10 * p386_cf (12 * p + 19) - 6 * p386_cf (12 * p + 18) + 5 * p386_cf (12 * p + 17) - p386_cf (12 * p + 16) - 5 * p386_cf (12 * p + 15) + 4 * p386_cf (12 * p + 14) - 4 * p386_cf (12 * p + 13) + 4 * p386_cf (12 * p + 12) + p386_cf (12 * p + 11) - 3 * p386_cf (12 * p + 10) + p386_cf (12 * p + 9) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_10 (p : ℕ) : p386_cf (12 * p + 34) =
    3 * p386_cf (12 * p + 33) - p386_cf (12 * p + 32) - 4 * p386_cf (12 * p + 31) + 4 * p386_cf (12 * p + 30) - 4 * p386_cf (12 * p + 29) + 5 * p386_cf (12 * p + 28) + p386_cf (12 * p + 27) - 5 * p386_cf (12 * p + 26) + 6 * p386_cf (12 * p + 25) - 10 * p386_cf (12 * p + 24) + 8 * p386_cf (12 * p + 23) - 8 * p386_cf (12 * p + 21) + 10 * p386_cf (12 * p + 20) - 6 * p386_cf (12 * p + 19) + 5 * p386_cf (12 * p + 18) - p386_cf (12 * p + 17) - 5 * p386_cf (12 * p + 16) + 4 * p386_cf (12 * p + 15) - 4 * p386_cf (12 * p + 14) + 4 * p386_cf (12 * p + 13) + p386_cf (12 * p + 12) - 3 * p386_cf (12 * p + 11) + p386_cf (12 * p + 10) := by
  simp only [p386_cf_shift]
  norm_num
  ring

theorem p386_rec_11 (p : ℕ) : p386_cf (12 * p + 35) =
    3 * p386_cf (12 * p + 34) - p386_cf (12 * p + 33) - 4 * p386_cf (12 * p + 32) + 4 * p386_cf (12 * p + 31) - 4 * p386_cf (12 * p + 30) + 5 * p386_cf (12 * p + 29) + p386_cf (12 * p + 28) - 5 * p386_cf (12 * p + 27) + 6 * p386_cf (12 * p + 26) - 10 * p386_cf (12 * p + 25) + 8 * p386_cf (12 * p + 24) - 8 * p386_cf (12 * p + 22) + 10 * p386_cf (12 * p + 21) - 6 * p386_cf (12 * p + 20) + 5 * p386_cf (12 * p + 19) - p386_cf (12 * p + 18) - 5 * p386_cf (12 * p + 17) + 4 * p386_cf (12 * p + 16) - 4 * p386_cf (12 * p + 15) + 4 * p386_cf (12 * p + 14) + p386_cf (12 * p + 13) - 3 * p386_cf (12 * p + 12) + p386_cf (12 * p + 11) := by
  simp only [p386_cf_shift]
  norm_num
  ring

/-- The recurrence in the form `a (m + 24) = ...`. -/
theorem p386_rec_big (m : ℕ) : p386_cf (m + 24) =
    3 * p386_cf (m + 23) - p386_cf (m + 22) - 4 * p386_cf (m + 21) + 4 * p386_cf (m + 20) - 4 * p386_cf (m + 19) + 5 * p386_cf (m + 18) + p386_cf (m + 17) - 5 * p386_cf (m + 16) + 6 * p386_cf (m + 15) - 10 * p386_cf (m + 14) + 8 * p386_cf (m + 13) - 8 * p386_cf (m + 11) + 10 * p386_cf (m + 10) - 6 * p386_cf (m + 9) + 5 * p386_cf (m + 8) - p386_cf (m + 7) - 5 * p386_cf (m + 6) + 4 * p386_cf (m + 5) - 4 * p386_cf (m + 4) + 4 * p386_cf (m + 3) + p386_cf (m + 2) - 3 * p386_cf (m + 1) + p386_cf (m) := by
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 12 ∧ m = 12 * p + r :=
    ⟨m / 12, m % 12, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_0 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_1 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_2 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_3 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_4 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_5 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_6 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_7 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_8 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_9 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_10 p
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact p386_rec_11 p

theorem p386_e (m k j : ℕ) (h : k + j = 24) : m + 24 - k = m + j := by omega

theorem p386_e24 (m : ℕ) : m + 24 - 24 = m := by omega

theorem p386_hC : ∀ c : ℕ, [c.AtLeastTwo] → (OfNat.ofNat c : ℚ⟦X⟧) = PowerSeries.C (OfNat.ofNat c) :=
  fun c _ => (map_ofNat PowerSeries.C c).symm

/-- The denominator, expanded. -/
theorem p386_den : ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 *
    (1 + X + X ^ 2) ^ 2 : ℚ⟦X⟧) =
    1 - PowerSeries.C 3 * X ^ 1 + X ^ 2 + PowerSeries.C 4 * X ^ 3 - PowerSeries.C 4 * X ^ 4 + PowerSeries.C 4 * X ^ 5 - PowerSeries.C 5 * X ^ 6 - X ^ 7 + PowerSeries.C 5 * X ^ 8 - PowerSeries.C 6 * X ^ 9 + PowerSeries.C 10 * X ^ 10 - PowerSeries.C 8 * X ^ 11 + PowerSeries.C 8 * X ^ 13 - PowerSeries.C 10 * X ^ 14 + PowerSeries.C 6 * X ^ 15 - PowerSeries.C 5 * X ^ 16 + X ^ 17 + PowerSeries.C 5 * X ^ 18 - PowerSeries.C 4 * X ^ 19 + PowerSeries.C 4 * X ^ 20 - PowerSeries.C 4 * X ^ 21 - X ^ 22 + PowerSeries.C 3 * X ^ 23 - X ^ 24 := by
  rw [← p386_hC 3, ← p386_hC 4, ← p386_hC 5, ← p386_hC 6, ← p386_hC 8, ← p386_hC 10]
  ring

/-- The numerator, expanded. -/
theorem p386_num : (X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 +
    12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 +
    33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 +
    2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21) :
    ℚ⟦X⟧) =
    X ^ 2 + PowerSeries.C 14 * X ^ 3 + PowerSeries.C 176 * X ^ 4 + PowerSeries.C 893 * X ^ 5 + PowerSeries.C 2861 * X ^ 6 + PowerSeries.C 6847 * X ^ 7 + PowerSeries.C 12704 * X ^ 8 + PowerSeries.C 20412 * X ^ 9 + PowerSeries.C 27052 * X ^ 10 + PowerSeries.C 33142 * X ^ 11 + PowerSeries.C 33910 * X ^ 12 + PowerSeries.C 33289 * X ^ 13 + PowerSeries.C 26586 * X ^ 14 + PowerSeries.C 20709 * X ^ 15 + PowerSeries.C 12212 * X ^ 16 + PowerSeries.C 7178 * X ^ 17 + PowerSeries.C 2639 * X ^ 18 + PowerSeries.C 1094 * X ^ 19 + PowerSeries.C 134 * X ^ 20 + PowerSeries.C 68 * X ^ 21 - PowerSeries.C 3 * X ^ 22 + PowerSeries.C 2 * X ^ 23 := by
  rw [← p386_hC 2, ← p386_hC 3, ← p386_hC 14, ← p386_hC 68, ← p386_hC 134, ← p386_hC 176, ← p386_hC 893, ← p386_hC 1094, ← p386_hC 2639, ← p386_hC 2861, ← p386_hC 6847, ← p386_hC 7178, ← p386_hC 12212, ← p386_hC 12704, ← p386_hC 20412, ← p386_hC 20709, ← p386_hC 26586, ← p386_hC 27052, ← p386_hC 33142, ← p386_hC 33289, ← p386_hC 33910]
  ring

/-- The `n`-th coefficient of the left-hand side of the g.f. identity. -/
def p386_L (n : ℕ) : ℚ :=
  p386_cf n - 3 * (if 1 ≤ n then p386_cf (n - 1) else 0) + (if 2 ≤ n then p386_cf (n - 2) else 0) + 4 * (if 3 ≤ n then p386_cf (n - 3) else 0) - 4 * (if 4 ≤ n then p386_cf (n - 4) else 0) + 4 * (if 5 ≤ n then p386_cf (n - 5) else 0) - 5 * (if 6 ≤ n then p386_cf (n - 6) else 0) - (if 7 ≤ n then p386_cf (n - 7) else 0) + 5 * (if 8 ≤ n then p386_cf (n - 8) else 0) - 6 * (if 9 ≤ n then p386_cf (n - 9) else 0) + 10 * (if 10 ≤ n then p386_cf (n - 10) else 0) - 8 * (if 11 ≤ n then p386_cf (n - 11) else 0) + 8 * (if 13 ≤ n then p386_cf (n - 13) else 0) - 10 * (if 14 ≤ n then p386_cf (n - 14) else 0) + 6 * (if 15 ≤ n then p386_cf (n - 15) else 0) - 5 * (if 16 ≤ n then p386_cf (n - 16) else 0) + (if 17 ≤ n then p386_cf (n - 17) else 0) + 5 * (if 18 ≤ n then p386_cf (n - 18) else 0) - 4 * (if 19 ≤ n then p386_cf (n - 19) else 0) + 4 * (if 20 ≤ n then p386_cf (n - 20) else 0) - 4 * (if 21 ≤ n then p386_cf (n - 21) else 0) - (if 22 ≤ n then p386_cf (n - 22) else 0) + 3 * (if 23 ≤ n then p386_cf (n - 23) else 0) - (if 24 ≤ n then p386_cf (n - 24) else 0)

/-- The `n`-th coefficient of the right-hand side of the g.f. identity. -/
def p386_R (n : ℕ) : ℚ :=
  (if n = 2 then 1 else 0) + (if 3 ≤ n then (if n - 3 = 0 then 14 else 0) else 0) + (if 4 ≤ n then (if n - 4 = 0 then 176 else 0) else 0) + (if 5 ≤ n then (if n - 5 = 0 then 893 else 0) else 0) + (if 6 ≤ n then (if n - 6 = 0 then 2861 else 0) else 0) + (if 7 ≤ n then (if n - 7 = 0 then 6847 else 0) else 0) + (if 8 ≤ n then (if n - 8 = 0 then 12704 else 0) else 0) + (if 9 ≤ n then (if n - 9 = 0 then 20412 else 0) else 0) + (if 10 ≤ n then (if n - 10 = 0 then 27052 else 0) else 0) + (if 11 ≤ n then (if n - 11 = 0 then 33142 else 0) else 0) + (if 12 ≤ n then (if n - 12 = 0 then 33910 else 0) else 0) + (if 13 ≤ n then (if n - 13 = 0 then 33289 else 0) else 0) + (if 14 ≤ n then (if n - 14 = 0 then 26586 else 0) else 0) + (if 15 ≤ n then (if n - 15 = 0 then 20709 else 0) else 0) + (if 16 ≤ n then (if n - 16 = 0 then 12212 else 0) else 0) + (if 17 ≤ n then (if n - 17 = 0 then 7178 else 0) else 0) + (if 18 ≤ n then (if n - 18 = 0 then 2639 else 0) else 0) + (if 19 ≤ n then (if n - 19 = 0 then 1094 else 0) else 0) + (if 20 ≤ n then (if n - 20 = 0 then 134 else 0) else 0) + (if 21 ≤ n then (if n - 21 = 0 then 68 else 0) else 0) - (if 22 ≤ n then (if n - 22 = 0 then 3 else 0) else 0) + (if 23 ≤ n then (if n - 23 = 0 then 2 else 0) else 0)

theorem p386_v_0 : p386_cf 0 = 0 := by norm_num [p386_cf]

theorem p386_v_1 : p386_cf 1 = 0 := by norm_num [p386_cf]

theorem p386_v_2 : p386_cf 2 = 1 := by norm_num [p386_cf]

theorem p386_v_3 : p386_cf 3 = 17 := by norm_num [p386_cf]

theorem p386_v_4 : p386_cf 4 = 226 := by norm_num [p386_cf]

theorem p386_v_5 : p386_cf 5 = 1550 := by norm_num [p386_cf]

theorem p386_v_6 : p386_cf 6 = 7221 := by norm_num [p386_cf]

theorem p386_v_7 : p386_cf 7 = 26120 := by norm_num [p386_cf]

theorem p386_v_8 : p386_cf 8 = 78484 := by norm_num [p386_cf]

theorem p386_v_9 : p386_cf 9 = 206242 := by norm_num [p386_cf]

theorem p386_v_10 : p386_cf 10 = 486640 := by norm_num [p386_cf]

theorem p386_v_11 : p386_cf 11 = 1056377 := by norm_num [p386_cf]

theorem p386_v_12 : p386_cf 12 = 2137506 := by norm_num [p386_cf]

theorem p386_v_13 : p386_cf 13 = 4085167 := by norm_num [p386_cf]

theorem p386_v_14 : p386_cf 14 = 7430276 := by norm_num [p386_cf]

theorem p386_v_15 : p386_cf 15 = 12964014 := by norm_num [p386_cf]

theorem p386_v_16 : p386_cf 16 = 21801632 := by norm_num [p386_cf]

theorem p386_v_17 : p386_cf 17 = 35520743 := by norm_num [p386_cf]

theorem p386_v_18 : p386_cf 18 = 56249658 := by norm_num [p386_cf]

theorem p386_v_19 : p386_cf 19 = 86880957 := by norm_num [p386_cf]

theorem p386_v_20 : p386_cf 20 = 131186720 := by norm_num [p386_cf]

theorem p386_v_21 : p386_cf 21 = 194133425 := by norm_num [p386_cf]

theorem p386_v_22 : p386_cf 22 = 282024809 := by norm_num [p386_cf]

theorem p386_v_23 : p386_cf 23 = 402949496 := by norm_num [p386_cf]

theorem p386_LR_0 : p386_L 0 = p386_R 0 := by
  norm_num [p386_L, p386_R, p386_v_0]

theorem p386_LR_1 : p386_L 1 = p386_R 1 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1]

theorem p386_LR_2 : p386_L 2 = p386_R 2 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2]

theorem p386_LR_3 : p386_L 3 = p386_R 3 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3]

theorem p386_LR_4 : p386_L 4 = p386_R 4 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4]

theorem p386_LR_5 : p386_L 5 = p386_R 5 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5]

theorem p386_LR_6 : p386_L 6 = p386_R 6 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6]

theorem p386_LR_7 : p386_L 7 = p386_R 7 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7]

theorem p386_LR_8 : p386_L 8 = p386_R 8 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8]

theorem p386_LR_9 : p386_L 9 = p386_R 9 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9]

theorem p386_LR_10 : p386_L 10 = p386_R 10 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10]

theorem p386_LR_11 : p386_L 11 = p386_R 11 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11]

theorem p386_LR_12 : p386_L 12 = p386_R 12 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12]

theorem p386_LR_13 : p386_L 13 = p386_R 13 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13]

theorem p386_LR_14 : p386_L 14 = p386_R 14 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14]

theorem p386_LR_15 : p386_L 15 = p386_R 15 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15]

theorem p386_LR_16 : p386_L 16 = p386_R 16 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16]

theorem p386_LR_17 : p386_L 17 = p386_R 17 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17]

theorem p386_LR_18 : p386_L 18 = p386_R 18 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17, p386_v_18]

theorem p386_LR_19 : p386_L 19 = p386_R 19 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17, p386_v_18, p386_v_19]

theorem p386_LR_20 : p386_L 20 = p386_R 20 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17, p386_v_18, p386_v_19, p386_v_20]

theorem p386_LR_21 : p386_L 21 = p386_R 21 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17, p386_v_18, p386_v_19, p386_v_20, p386_v_21]

theorem p386_LR_22 : p386_L 22 = p386_R 22 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17, p386_v_18, p386_v_19, p386_v_20, p386_v_21, p386_v_22]

theorem p386_LR_23 : p386_L 23 = p386_R 23 := by
  norm_num [p386_L, p386_R, p386_v_0, p386_v_1, p386_v_2, p386_v_3, p386_v_4, p386_v_5, p386_v_6, p386_v_7, p386_v_8, p386_v_9, p386_v_10, p386_v_11, p386_v_12, p386_v_13, p386_v_14, p386_v_15, p386_v_16, p386_v_17, p386_v_18, p386_v_19, p386_v_20, p386_v_21, p386_v_22, p386_v_23]

theorem p386_LR_big (m : ℕ) : p386_L (m + 24) = p386_R (m + 24) := by
  have hr := p386_rec_big m
  unfold p386_L p386_R
  simp only [p386_e m 1 23 rfl, p386_e m 2 22 rfl, p386_e m 3 21 rfl, p386_e m 4 20 rfl, p386_e m 5 19 rfl, p386_e m 6 18 rfl, p386_e m 7 17 rfl, p386_e m 8 16 rfl, p386_e m 9 15 rfl, p386_e m 10 14 rfl, p386_e m 11 13 rfl, p386_e m 12 12 rfl, p386_e m 13 11 rfl, p386_e m 14 10 rfl, p386_e m 15 9 rfl, p386_e m 16 8 rfl, p386_e m 17 7 rfl, p386_e m 18 6 rfl, p386_e m 19 5 rfl, p386_e m 20 4 rfl, p386_e m 21 3 rfl, p386_e m 22 2 rfl, p386_e m 23 1 rfl, p386_e24 m]
  simp
  linarith

theorem p386_LR (n : ℕ) : p386_L n = p386_R n := by
  rcases Nat.lt_or_ge n 24 with h | h
  · interval_cases n
    exacts [p386_LR_0, p386_LR_1, p386_LR_2, p386_LR_3, p386_LR_4, p386_LR_5, p386_LR_6, p386_LR_7, p386_LR_8, p386_LR_9, p386_LR_10, p386_LR_11, p386_LR_12, p386_LR_13, p386_LR_14, p386_LR_15, p386_LR_16, p386_LR_17, p386_LR_18, p386_LR_19, p386_LR_20, p386_LR_21, p386_LR_22, p386_LR_23]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    exact p386_LR_big m

/-- Barker's g.f. for the closed form. -/
theorem p386_gf_cf :
    (PowerSeries.mk p386_cf * ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 *
        (1 + X + X ^ 2) ^ 2) =
      X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 +
        12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 +
        33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 +
        2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21)) := by
  rw [p386_den, p386_num]
  simp only [mul_add, mul_sub, mul_one, mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 3) (X ^ 1), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 4) (X ^ 3), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 4) (X ^ 4), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 4) (X ^ 5), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 5) (X ^ 6), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 5) (X ^ 8), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 6) (X ^ 9), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 10) (X ^ 10), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 8) (X ^ 11), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 8) (X ^ 13), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 10) (X ^ 14), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 6) (X ^ 15), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 5) (X ^ 16), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 5) (X ^ 18), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 4) (X ^ 19), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 4) (X ^ 20), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 4) (X ^ 21), mul_left_comm (PowerSeries.mk p386_cf) (PowerSeries.C 3) (X ^ 23)]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  have hk := p386_LR n
  unfold p386_L p386_R at hk
  linarith

/-- Barker's g.f. and recurrence for the closed form. -/
theorem p386_main_cf :
    (PowerSeries.mk p386_cf * ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 *
        (1 + X + X ^ 2) ^ 2) =
      X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 +
        12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 +
        33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 +
        2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21)) ∧
    (∀ n : ℕ, 25 ≤ n → p386_cf n = 3 * p386_cf (n - 1) - p386_cf (n - 2) - 4 * p386_cf (n - 3) + 4 * p386_cf (n - 4) -
      4 * p386_cf (n - 5) + 5 * p386_cf (n - 6) + p386_cf (n - 7) - 5 * p386_cf (n - 8) + 6 * p386_cf (n - 9) -
      10 * p386_cf (n - 10) + 8 * p386_cf (n - 11) - 8 * p386_cf (n - 13) + 10 * p386_cf (n - 14) - 6 * p386_cf (n - 15) +
      5 * p386_cf (n - 16) - p386_cf (n - 17) - 5 * p386_cf (n - 18) + 4 * p386_cf (n - 19) - 4 * p386_cf (n - 20) +
      4 * p386_cf (n - 21) + p386_cf (n - 22) - 3 * p386_cf (n - 23) + p386_cf (n - 24)) := by
  refine ⟨p386_gf_cf, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
  rw [p386_e m 1 23 rfl, p386_e m 2 22 rfl, p386_e m 3 21 rfl, p386_e m 4 20 rfl, p386_e m 5 19 rfl, p386_e m 6 18 rfl, p386_e m 7 17 rfl, p386_e m 8 16 rfl, p386_e m 9 15 rfl, p386_e m 10 14 rfl, p386_e m 11 13 rfl, p386_e m 13 11 rfl, p386_e m 14 10 rfl, p386_e m 15 9 rfl, p386_e m 16 8 rfl, p386_e m 17 7 rfl, p386_e m 18 6 rfl, p386_e m 19 5 rfl, p386_e m 20 4 rfl, p386_e m 21 3 rfl, p386_e m 22 2 rfl, p386_e m 23 1 rfl, p386_e24 m]
  exact p386_rec_big m

/-! ### M8: the mean of the eight fixed-set counts is the closed form -/

/-- `p386_S d n` is the sum of `max (n - d h) 0` over `h ≥ 1`. -/
def p386_S (d n : ℕ) : ℕ := ∑ h ∈ Finset.range n, (n - d * (h + 1))

theorem p386_S_step (k n : ℕ) : p386_S (k + 1) (n + (k + 1)) = p386_S (k + 1) n + n := by
  unfold p386_S
  rw [show n + (k + 1) = (n + k) + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range n, (n + k + 1 - (k + 1) * (x + 1 + 1)) =
      ∑ x ∈ Finset.range n, (n - (k + 1) * (x + 1)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have e : (k + 1) * (x + 1 + 1) = (k + 1) * (x + 1) + (k + 1) := by ring
    rw [e]
    omega
  have h2 : ∑ x ∈ Finset.range k, (n + k + 1 - (k + 1) * (n + x + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have e : (k + 1) * (n + x + 1 + 1) = k * (n + x + 1 + 1) + (n + x + 1 + 1) := by ring
    have e1 : k ≤ k * (n + x + 1 + 1) := Nat.le_mul_of_pos_right k (by omega)
    omega
  have e0 : n + k + 1 - (k + 1) * (0 + 1) = n := by
    have e : (k + 1) * (0 + 1) = k + 1 := by ring
    omega
  rw [h1, h2, e0, add_zero]

theorem p386_S2_step (n : ℕ) : p386_S 2 (n + 2) = p386_S 2 n + n := p386_S_step 1 n

theorem p386_S2_12 (n : ℕ) : p386_S 2 (n + 12) = p386_S 2 n + 6 * n + 30 := by
  have a0 : p386_S 2 (n + 2) = p386_S 2 n + n := p386_S2_step n
  have a1 : p386_S 2 (n + 4) = p386_S 2 (n + 2) + (n + 2) := p386_S2_step (n + 2)
  have a2 : p386_S 2 (n + 6) = p386_S 2 (n + 4) + (n + 4) := p386_S2_step (n + 4)
  have a3 : p386_S 2 (n + 8) = p386_S 2 (n + 6) + (n + 6) := p386_S2_step (n + 6)
  have a4 : p386_S 2 (n + 10) = p386_S 2 (n + 8) + (n + 8) := p386_S2_step (n + 8)
  have a5 : p386_S 2 (n + 12) = p386_S 2 (n + 10) + (n + 10) := p386_S2_step (n + 10)
  omega

theorem p386_S2_cf (q r : ℕ) : ((p386_S 2 (12 * q + r) : ℕ) : ℚ) =
    36 * (q : ℚ) ^ 2 + (6 * (r : ℚ) - 6) * (q : ℚ) + ((p386_S 2 r : ℕ) : ℚ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 12 * (q + 1) + r = (12 * q + r) + 12 := by ring
    rw [e, p386_S2_12]
    push_cast
    rw [ih]
    ring

theorem p386_S2_v0 : p386_S 2 0 = 0 := by decide

theorem p386_S2_v1 : p386_S 2 1 = 0 := by decide

theorem p386_S2_v2 : p386_S 2 2 = 0 := by decide

theorem p386_S2_v3 : p386_S 2 3 = 1 := by decide

theorem p386_S2_v4 : p386_S 2 4 = 2 := by decide

theorem p386_S2_v5 : p386_S 2 5 = 4 := by decide

theorem p386_S2_v6 : p386_S 2 6 = 6 := by decide

theorem p386_S2_v7 : p386_S 2 7 = 9 := by decide

theorem p386_S2_v8 : p386_S 2 8 = 12 := by decide

theorem p386_S2_v9 : p386_S 2 9 = 16 := by decide

theorem p386_S2_v10 : p386_S 2 10 = 20 := by decide

theorem p386_S2_v11 : p386_S 2 11 = 25 := by decide

theorem p386_S3_step (n : ℕ) : p386_S 3 (n + 3) = p386_S 3 n + n := p386_S_step 2 n

theorem p386_S3_12 (n : ℕ) : p386_S 3 (n + 12) = p386_S 3 n + 4 * n + 18 := by
  have a0 : p386_S 3 (n + 3) = p386_S 3 n + n := p386_S3_step n
  have a1 : p386_S 3 (n + 6) = p386_S 3 (n + 3) + (n + 3) := p386_S3_step (n + 3)
  have a2 : p386_S 3 (n + 9) = p386_S 3 (n + 6) + (n + 6) := p386_S3_step (n + 6)
  have a3 : p386_S 3 (n + 12) = p386_S 3 (n + 9) + (n + 9) := p386_S3_step (n + 9)
  omega

theorem p386_S3_cf (q r : ℕ) : ((p386_S 3 (12 * q + r) : ℕ) : ℚ) =
    24 * (q : ℚ) ^ 2 + (4 * (r : ℚ) - 6) * (q : ℚ) + ((p386_S 3 r : ℕ) : ℚ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 12 * (q + 1) + r = (12 * q + r) + 12 := by ring
    rw [e, p386_S3_12]
    push_cast
    rw [ih]
    ring

theorem p386_S3_v0 : p386_S 3 0 = 0 := by decide

theorem p386_S3_v1 : p386_S 3 1 = 0 := by decide

theorem p386_S3_v2 : p386_S 3 2 = 0 := by decide

theorem p386_S3_v3 : p386_S 3 3 = 0 := by decide

theorem p386_S3_v4 : p386_S 3 4 = 1 := by decide

theorem p386_S3_v5 : p386_S 3 5 = 2 := by decide

theorem p386_S3_v6 : p386_S 3 6 = 3 := by decide

theorem p386_S3_v7 : p386_S 3 7 = 5 := by decide

theorem p386_S3_v8 : p386_S 3 8 = 7 := by decide

theorem p386_S3_v9 : p386_S 3 9 = 9 := by decide

theorem p386_S3_v10 : p386_S 3 10 = 12 := by decide

theorem p386_S3_v11 : p386_S 3 11 = 15 := by decide

theorem p386_S4_step (n : ℕ) : p386_S 4 (n + 4) = p386_S 4 n + n := p386_S_step 3 n

theorem p386_S4_12 (n : ℕ) : p386_S 4 (n + 12) = p386_S 4 n + 3 * n + 12 := by
  have a0 : p386_S 4 (n + 4) = p386_S 4 n + n := p386_S4_step n
  have a1 : p386_S 4 (n + 8) = p386_S 4 (n + 4) + (n + 4) := p386_S4_step (n + 4)
  have a2 : p386_S 4 (n + 12) = p386_S 4 (n + 8) + (n + 8) := p386_S4_step (n + 8)
  omega

theorem p386_S4_cf (q r : ℕ) : ((p386_S 4 (12 * q + r) : ℕ) : ℚ) =
    18 * (q : ℚ) ^ 2 + (3 * (r : ℚ) - 6) * (q : ℚ) + ((p386_S 4 r : ℕ) : ℚ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 12 * (q + 1) + r = (12 * q + r) + 12 := by ring
    rw [e, p386_S4_12]
    push_cast
    rw [ih]
    ring

theorem p386_S4_v0 : p386_S 4 0 = 0 := by decide

theorem p386_S4_v1 : p386_S 4 1 = 0 := by decide

theorem p386_S4_v2 : p386_S 4 2 = 0 := by decide

theorem p386_S4_v3 : p386_S 4 3 = 0 := by decide

theorem p386_S4_v4 : p386_S 4 4 = 0 := by decide

theorem p386_S4_v5 : p386_S 4 5 = 1 := by decide

theorem p386_S4_v6 : p386_S 4 6 = 2 := by decide

theorem p386_S4_v7 : p386_S 4 7 = 3 := by decide

theorem p386_S4_v8 : p386_S 4 8 = 4 := by decide

theorem p386_S4_v9 : p386_S 4 9 = 6 := by decide

theorem p386_S4_v10 : p386_S 4 10 = 8 := by decide

theorem p386_S4_v11 : p386_S 4 11 = 10 := by decide

theorem p386_choose3 (N : ℕ) : ((N.choose 3 : ℕ) : ℚ) = (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

theorem p386_choose4 (N : ℕ) : ((N.choose 4 : ℕ) : ℚ) =
    (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * ((N : ℚ) - 3) / 24 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, p386_choose3]
    push_cast
    ring

/-- The count of an axis reflection, as an equation without subtraction. -/
def p386_Axis (n f : ℕ) : Prop :=
  (n % 2 = 0 → f + n * ((n + 2) / 6) = (n * n / 2).choose 2) ∧
  (n % 2 = 1 → f + n * ((n - 1) / 2 / 3) + p386_S 2 n * n =
    (n.choose 2).choose 2 + n.choose 2 * (n - 1).choose 2 + n.choose 4 +
      (p386_S 3 n + 2 * p386_S 4 n) + 3 * p386_S 2 n)

/-- The five fixed-set counts (identity, quarter turn, half turn, diagonal reflection, axis
reflection twice), as equations without subtraction. -/
def p386_Hyp (n f0 f1 f2 f4 f5 f7 : ℕ) : Prop :=
  f0 + 2 * n * p386_S 2 n * (n * n) =
    (n * n).choose 4 + 2 * n * (p386_S 3 n + 2 * p386_S 4 n) + 6 * n * p386_S 2 n ∧
  f1 = n * n / 4 ∧
  f2 + 2 * (n % 2) * ((n - 1) / 2 / 3) = (n * n / 2).choose 2 ∧
  f4 = n.choose 4 + n.choose 2 * n.choose 2 + (n.choose 2).choose 2 ∧
  p386_Axis n f5 ∧ p386_Axis n f7

theorem p386_res_0 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 0) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 0) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 0) * (12 * q + 0) = 144 * (q * q) + 0 * q + 0 := by ring
  have hd4 : (12 * q + 0) * (12 * q + 0) / 4 = 36 * (q * q) + 0 * q + 0 := by omega
  have hd2 : (12 * q + 0) * (12 * q + 0) / 2 = 72 * (q * q) + 0 * q + 0 := by omega
  have hm : (12 * q + 0) % 2 = 0 := by omega
  have h6 : (12 * q + 0 + 2) / 6 = 2 * q + 0 := by omega
  have h5o := h5.1 hm
  have h7o := h7.1 hm
  rw [h6, hd2] at h5o h7o
  rw [hd2, hm] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v0, p386_S3_v0,
    p386_S4_v0] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_1 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 1) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 1) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 1) * (12 * q + 1) = 144 * (q * q) + 24 * q + 1 := by ring
  have hd4 : (12 * q + 1) * (12 * q + 1) / 4 = 36 * (q * q) + 6 * q + 0 := by omega
  have hd2 : (12 * q + 1) * (12 * q + 1) / 2 = 72 * (q * q) + 12 * q + 0 := by omega
  have hm : (12 * q + 1) % 2 = 1 := by omega
  have hL : (12 * q + 1 - 1) / 2 / 3 = 2 * q + 0 := by omega
  have hp : 12 * q + 1 - 1 = 12 * q + 0 := by omega
  have h5o := h5.2 hm
  have h7o := h7.2 hm
  rw [hL, hp] at h5o h7o
  rw [hd2, hm, hL] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v1, p386_S3_v1,
    p386_S4_v1] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_2 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 2) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 2) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 2) * (12 * q + 2) = 144 * (q * q) + 48 * q + 4 := by ring
  have hd4 : (12 * q + 2) * (12 * q + 2) / 4 = 36 * (q * q) + 12 * q + 1 := by omega
  have hd2 : (12 * q + 2) * (12 * q + 2) / 2 = 72 * (q * q) + 24 * q + 2 := by omega
  have hm : (12 * q + 2) % 2 = 0 := by omega
  have h6 : (12 * q + 2 + 2) / 6 = 2 * q + 0 := by omega
  have h5o := h5.1 hm
  have h7o := h7.1 hm
  rw [h6, hd2] at h5o h7o
  rw [hd2, hm] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v2, p386_S3_v2,
    p386_S4_v2] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_3 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 3) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 3) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 3) * (12 * q + 3) = 144 * (q * q) + 72 * q + 9 := by ring
  have hd4 : (12 * q + 3) * (12 * q + 3) / 4 = 36 * (q * q) + 18 * q + 2 := by omega
  have hd2 : (12 * q + 3) * (12 * q + 3) / 2 = 72 * (q * q) + 36 * q + 4 := by omega
  have hm : (12 * q + 3) % 2 = 1 := by omega
  have hL : (12 * q + 3 - 1) / 2 / 3 = 2 * q + 0 := by omega
  have hp : 12 * q + 3 - 1 = 12 * q + 2 := by omega
  have h5o := h5.2 hm
  have h7o := h7.2 hm
  rw [hL, hp] at h5o h7o
  rw [hd2, hm, hL] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v3, p386_S3_v3,
    p386_S4_v3] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_4 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 4) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 4) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 4) * (12 * q + 4) = 144 * (q * q) + 96 * q + 16 := by ring
  have hd4 : (12 * q + 4) * (12 * q + 4) / 4 = 36 * (q * q) + 24 * q + 4 := by omega
  have hd2 : (12 * q + 4) * (12 * q + 4) / 2 = 72 * (q * q) + 48 * q + 8 := by omega
  have hm : (12 * q + 4) % 2 = 0 := by omega
  have h6 : (12 * q + 4 + 2) / 6 = 2 * q + 1 := by omega
  have h5o := h5.1 hm
  have h7o := h7.1 hm
  rw [h6, hd2] at h5o h7o
  rw [hd2, hm] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v4, p386_S3_v4,
    p386_S4_v4] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_5 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 5) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 5) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 5) * (12 * q + 5) = 144 * (q * q) + 120 * q + 25 := by ring
  have hd4 : (12 * q + 5) * (12 * q + 5) / 4 = 36 * (q * q) + 30 * q + 6 := by omega
  have hd2 : (12 * q + 5) * (12 * q + 5) / 2 = 72 * (q * q) + 60 * q + 12 := by omega
  have hm : (12 * q + 5) % 2 = 1 := by omega
  have hL : (12 * q + 5 - 1) / 2 / 3 = 2 * q + 0 := by omega
  have hp : 12 * q + 5 - 1 = 12 * q + 4 := by omega
  have h5o := h5.2 hm
  have h7o := h7.2 hm
  rw [hL, hp] at h5o h7o
  rw [hd2, hm, hL] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v5, p386_S3_v5,
    p386_S4_v5] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_6 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 6) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 6) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 6) * (12 * q + 6) = 144 * (q * q) + 144 * q + 36 := by ring
  have hd4 : (12 * q + 6) * (12 * q + 6) / 4 = 36 * (q * q) + 36 * q + 9 := by omega
  have hd2 : (12 * q + 6) * (12 * q + 6) / 2 = 72 * (q * q) + 72 * q + 18 := by omega
  have hm : (12 * q + 6) % 2 = 0 := by omega
  have h6 : (12 * q + 6 + 2) / 6 = 2 * q + 1 := by omega
  have h5o := h5.1 hm
  have h7o := h7.1 hm
  rw [h6, hd2] at h5o h7o
  rw [hd2, hm] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v6, p386_S3_v6,
    p386_S4_v6] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_7 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 7) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 7) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 7) * (12 * q + 7) = 144 * (q * q) + 168 * q + 49 := by ring
  have hd4 : (12 * q + 7) * (12 * q + 7) / 4 = 36 * (q * q) + 42 * q + 12 := by omega
  have hd2 : (12 * q + 7) * (12 * q + 7) / 2 = 72 * (q * q) + 84 * q + 24 := by omega
  have hm : (12 * q + 7) % 2 = 1 := by omega
  have hL : (12 * q + 7 - 1) / 2 / 3 = 2 * q + 1 := by omega
  have hp : 12 * q + 7 - 1 = 12 * q + 6 := by omega
  have h5o := h5.2 hm
  have h7o := h7.2 hm
  rw [hL, hp] at h5o h7o
  rw [hd2, hm, hL] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v7, p386_S3_v7,
    p386_S4_v7] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_8 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 8) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 8) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 8) * (12 * q + 8) = 144 * (q * q) + 192 * q + 64 := by ring
  have hd4 : (12 * q + 8) * (12 * q + 8) / 4 = 36 * (q * q) + 48 * q + 16 := by omega
  have hd2 : (12 * q + 8) * (12 * q + 8) / 2 = 72 * (q * q) + 96 * q + 32 := by omega
  have hm : (12 * q + 8) % 2 = 0 := by omega
  have h6 : (12 * q + 8 + 2) / 6 = 2 * q + 1 := by omega
  have h5o := h5.1 hm
  have h7o := h7.1 hm
  rw [h6, hd2] at h5o h7o
  rw [hd2, hm] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v8, p386_S3_v8,
    p386_S4_v8] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_9 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 9) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 9) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 9) * (12 * q + 9) = 144 * (q * q) + 216 * q + 81 := by ring
  have hd4 : (12 * q + 9) * (12 * q + 9) / 4 = 36 * (q * q) + 54 * q + 20 := by omega
  have hd2 : (12 * q + 9) * (12 * q + 9) / 2 = 72 * (q * q) + 108 * q + 40 := by omega
  have hm : (12 * q + 9) % 2 = 1 := by omega
  have hL : (12 * q + 9 - 1) / 2 / 3 = 2 * q + 1 := by omega
  have hp : 12 * q + 9 - 1 = 12 * q + 8 := by omega
  have h5o := h5.2 hm
  have h7o := h7.2 hm
  rw [hL, hp] at h5o h7o
  rw [hd2, hm, hL] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v9, p386_S3_v9,
    p386_S4_v9] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_10 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 10) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 10) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 10) * (12 * q + 10) = 144 * (q * q) + 240 * q + 100 := by ring
  have hd4 : (12 * q + 10) * (12 * q + 10) / 4 = 36 * (q * q) + 60 * q + 25 := by omega
  have hd2 : (12 * q + 10) * (12 * q + 10) / 2 = 72 * (q * q) + 120 * q + 50 := by omega
  have hm : (12 * q + 10) % 2 = 0 := by omega
  have h6 : (12 * q + 10 + 2) / 6 = 2 * q + 2 := by omega
  have h5o := h5.1 hm
  have h7o := h7.1 hm
  rw [h6, hd2] at h5o h7o
  rw [hd2, hm] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v10, p386_S3_v10,
    p386_S4_v10] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

theorem p386_res_11 (q f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp (12 * q + 11) f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf (12 * q + 11) := by
  obtain ⟨h0, h1, h2, h4, h5, h7⟩ := h
  have hsq : (12 * q + 11) * (12 * q + 11) = 144 * (q * q) + 264 * q + 121 := by ring
  have hd4 : (12 * q + 11) * (12 * q + 11) / 4 = 36 * (q * q) + 66 * q + 30 := by omega
  have hd2 : (12 * q + 11) * (12 * q + 11) / 2 = 72 * (q * q) + 132 * q + 60 := by omega
  have hm : (12 * q + 11) % 2 = 1 := by omega
  have hL : (12 * q + 11 - 1) / 2 / 3 = 2 * q + 1 := by omega
  have hp : 12 * q + 11 - 1 = 12 * q + 10 := by omega
  have h5o := h5.2 hm
  have h7o := h7.2 hm
  rw [hL, hp] at h5o h7o
  rw [hd2, hm, hL] at h2
  rw [hd4] at h1
  have h0c := congrArg (Nat.cast : ℕ → ℚ) h0
  have h1c := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2c := congrArg (Nat.cast : ℕ → ℚ) h2
  have h4c := congrArg (Nat.cast : ℕ → ℚ) h4
  have h5oc := congrArg (Nat.cast : ℕ → ℚ) h5o
  have h7oc := congrArg (Nat.cast : ℕ → ℚ) h7o
  push_cast [p386_choose4, Nat.cast_choose_two, p386_S2_cf, p386_S3_cf, p386_S4_cf, p386_S2_v11, p386_S3_v11,
    p386_S4_v11] at h0c h1c h2c h4c h5oc h7oc
  rw [p386_cf_shift]
  norm_num
  linarith

/-- Assembly: the mean of the eight fixed-set counts is the closed form of the entry. -/
theorem p386_assembly (n f0 f1 f2 f4 f5 f7 : ℕ) (h : p386_Hyp n f0 f1 f2 f4 f5 f7) :
    (f0 : ℚ) + 2 * (f1 : ℚ) + (f2 : ℚ) + 2 * (f4 : ℚ) + (f5 : ℚ) + (f7 : ℚ) = 8 * p386_cf n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r :=
    ⟨n / 12, n % 12, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  exacts [p386_res_0 q f0 f1 f2 f4 f5 f7 h, p386_res_1 q f0 f1 f2 f4 f5 f7 h, p386_res_2 q f0 f1 f2 f4 f5 f7 h, p386_res_3 q f0 f1 f2 f4 f5 f7 h, p386_res_4 q f0 f1 f2 f4 f5 f7 h, p386_res_5 q f0 f1 f2 f4 f5 f7 h, p386_res_6 q f0 f1 f2 f4 f5 f7 h, p386_res_7 q f0 f1 f2 f4 f5 f7 h, p386_res_8 q f0 f1 f2 f4 f5 f7 h, p386_res_9 q f0 f1 f2 f4 f5 f7 h, p386_res_10 q f0 f1 f2 f4 f5 f7 h, p386_res_11 q f0 f1 f2 f4 f5 f7 h]

/-! ### M2: the group of the eight symmetries and the lemma that is not Burnside's -/

/-- Multiplication table of the eight symmetries (`p386_mul g h` is `g` after `h`). -/
def p386_mul (g h : Fin 8) : Fin 8 :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 0, 7, 4, 5, 6, 2, 3, 0, 1, 6, 7, 4, 5, 3, 0, 1, 2, 5, 6, 7, 4, 4, 5, 6, 7, 0, 1, 2, 3, 5, 6, 7, 4, 3, 0, 1, 2, 6, 7, 4, 5, 2, 3, 0, 1, 7, 4, 5, 6, 1, 2, 3, 0] : List (Fin 8)).getD (8 * g.val + h.val) 0

/-- Inverses. -/
def p386_inv (g : Fin 8) : Fin 8 :=
  ([0, 3, 2, 1, 4, 5, 6, 7] : List (Fin 8)).getD g.val 0

theorem p386_mul_assoc : ∀ a b c : Fin 8,
    p386_mul (p386_mul a b) c = p386_mul a (p386_mul b c) := by decide +kernel

theorem p386_one_mul : ∀ a : Fin 8, p386_mul 0 a = a := by decide +kernel

theorem p386_mul_one : ∀ a : Fin 8, p386_mul a 0 = a := by decide +kernel

theorem p386_inv_mul : ∀ a : Fin 8, p386_mul (p386_inv a) a = 0 := by decide +kernel

/-- The group of the eight symmetries (a copy of `Fin 8`). -/
def p386_G : Type := Fin 8

instance p386_fintypeG : Fintype p386_G := inferInstanceAs (Fintype (Fin 8))

instance p386_decEqG : DecidableEq p386_G := inferInstanceAs (DecidableEq (Fin 8))

instance p386_groupG : Group p386_G where
  mul := p386_mul
  mul_assoc := p386_mul_assoc
  one := (0 : Fin 8)
  one_mul := p386_one_mul
  mul_one := p386_mul_one
  inv := p386_inv
  inv_mul_cancel := p386_inv_mul

theorem p386_fin8 (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (g : Fin 8) : P g := by
  fin_cases g
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The `g`-th symmetry of the grid. -/
def p386_act (n : ℕ) (g : Fin 8) : Fin n × Fin n → Fin n × Fin n :=
  (OMA.S_oeis_a296999.syms n)[g.val]'g.isLt

theorem p386_act_0 (n : ℕ) : p386_act n 0 = fun p => p := rfl

theorem p386_act_1 (n : ℕ) : p386_act n 1 = fun p => (p.2, p.1.rev) := rfl

theorem p386_act_2 (n : ℕ) : p386_act n 2 = fun p => (p.1.rev, p.2.rev) := rfl

theorem p386_act_3 (n : ℕ) : p386_act n 3 = fun p => (p.2.rev, p.1) := rfl

theorem p386_act_4 (n : ℕ) : p386_act n 4 = fun p => (p.2, p.1) := rfl

theorem p386_act_5 (n : ℕ) : p386_act n 5 = fun p => (p.1.rev, p.2) := rfl

theorem p386_act_6 (n : ℕ) : p386_act n 6 = fun p => (p.2.rev, p.1.rev) := rfl

theorem p386_act_7 (n : ℕ) : p386_act n 7 = fun p => (p.1, p.2.rev) := rfl

theorem p386_am_0_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 0) p = p386_act n 0 (p386_act n 0 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1, p.2)
  rfl

theorem p386_am_0_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 1) p = p386_act n 0 (p386_act n 1 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2, p.1.rev)
  rfl

theorem p386_am_0_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 2) p = p386_act n 0 (p386_act n 2 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_0_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 3) p = p386_act n 0 (p386_act n 3 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1)
  rfl

theorem p386_am_0_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 4) p = p386_act n 0 (p386_act n 4 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2, p.1)
  rfl

theorem p386_am_0_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 5) p = p386_act n 0 (p386_act n 5 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2)
  rfl

theorem p386_am_0_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 6) p = p386_act n 0 (p386_act n 6 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_0_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 0 7) p = p386_act n 0 (p386_act n 7 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1, p.2.rev)
  rfl

theorem p386_am_1_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 0) p = p386_act n 1 (p386_act n 0 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2, p.1.rev)
  rfl

theorem p386_am_1_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 1) p = p386_act n 1 (p386_act n 1 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_1_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 2) p = p386_act n 1 (p386_act n 2 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_1_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 3) p = p386_act n 1 (p386_act n 3 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1, p.2.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_1_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 4) p = p386_act n 1 (p386_act n 4 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1, p.2.rev)
  rfl

theorem p386_am_1_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 5) p = p386_act n 1 (p386_act n 5 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2, p.1.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_1_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 6) p = p386_act n 1 (p386_act n 6 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_1_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 1 7) p = p386_act n 1 (p386_act n 7 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_2_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 0) p = p386_act n 2 (p386_act n 0 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_2_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 1) p = p386_act n 2 (p386_act n 1 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_2_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 2) p = p386_act n 2 (p386_act n 2 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1.rev.rev, p.2.rev.rev)
  rw [Fin.rev_rev, Fin.rev_rev]

theorem p386_am_2_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 3) p = p386_act n 2 (p386_act n 3 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2.rev.rev, p.1.rev)
  rw [Fin.rev_rev]

theorem p386_am_2_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 4) p = p386_act n 2 (p386_act n 4 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_2_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 5) p = p386_act n 2 (p386_act n 5 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1.rev.rev, p.2.rev)
  rw [Fin.rev_rev]

theorem p386_am_2_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 6) p = p386_act n 2 (p386_act n 6 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2.rev.rev, p.1.rev.rev)
  rw [Fin.rev_rev, Fin.rev_rev]

theorem p386_am_2_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 2 7) p = p386_act n 2 (p386_act n 7 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_3_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 0) p = p386_act n 3 (p386_act n 0 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1)
  rfl

theorem p386_am_3_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 1) p = p386_act n 3 (p386_act n 1 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1.rev.rev, p.2)
  rw [Fin.rev_rev]

theorem p386_am_3_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 2) p = p386_act n 3 (p386_act n 2 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2.rev.rev, p.1.rev)
  rw [Fin.rev_rev]

theorem p386_am_3_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 3) p = p386_act n 3 (p386_act n 3 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_3_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 4) p = p386_act n 3 (p386_act n 4 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2)
  rfl

theorem p386_am_3_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 5) p = p386_act n 3 (p386_act n 5 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_3_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 6) p = p386_act n 3 (p386_act n 6 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1.rev.rev, p.2.rev)
  rw [Fin.rev_rev]

theorem p386_am_3_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 3 7) p = p386_act n 3 (p386_act n 7 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2.rev.rev, p.1)
  rw [Fin.rev_rev]

theorem p386_am_4_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 0) p = p386_act n 4 (p386_act n 0 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2, p.1)
  rfl

theorem p386_am_4_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 1) p = p386_act n 4 (p386_act n 1 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2)
  rfl

theorem p386_am_4_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 2) p = p386_act n 4 (p386_act n 2 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_4_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 3) p = p386_act n 4 (p386_act n 3 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1, p.2.rev)
  rfl

theorem p386_am_4_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 4) p = p386_act n 4 (p386_act n 4 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1, p.2)
  rfl

theorem p386_am_4_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 5) p = p386_act n 4 (p386_act n 5 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2, p.1.rev)
  rfl

theorem p386_am_4_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 6) p = p386_act n 4 (p386_act n 6 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_4_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 4 7) p = p386_act n 4 (p386_act n 7 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1)
  rfl

theorem p386_am_5_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 0) p = p386_act n 5 (p386_act n 0 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2)
  rfl

theorem p386_am_5_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 1) p = p386_act n 5 (p386_act n 1 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_5_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 2) p = p386_act n 5 (p386_act n 2 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1.rev.rev, p.2.rev)
  rw [Fin.rev_rev]

theorem p386_am_5_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 3) p = p386_act n 5 (p386_act n 3 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2.rev.rev, p.1)
  rw [Fin.rev_rev]

theorem p386_am_5_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 4) p = p386_act n 5 (p386_act n 4 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1)
  rfl

theorem p386_am_5_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 5) p = p386_act n 5 (p386_act n 5 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1.rev.rev, p.2)
  rw [Fin.rev_rev]

theorem p386_am_5_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 6) p = p386_act n 5 (p386_act n 6 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2.rev.rev, p.1.rev)
  rw [Fin.rev_rev]

theorem p386_am_5_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 5 7) p = p386_act n 5 (p386_act n 7 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_6_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 0) p = p386_act n 6 (p386_act n 0 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_6_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 1) p = p386_act n 6 (p386_act n 1 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1.rev.rev, p.2.rev)
  rw [Fin.rev_rev]

theorem p386_am_6_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 2) p = p386_act n 6 (p386_act n 2 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2.rev.rev, p.1.rev.rev)
  rw [Fin.rev_rev, Fin.rev_rev]

theorem p386_am_6_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 3) p = p386_act n 6 (p386_act n 3 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_6_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 4) p = p386_act n 6 (p386_act n 4 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_6_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 5) p = p386_act n 6 (p386_act n 5 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_6_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 6) p = p386_act n 6 (p386_act n 6 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1.rev.rev, p.2.rev.rev)
  rw [Fin.rev_rev, Fin.rev_rev]

theorem p386_am_6_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 6 7) p = p386_act n 6 (p386_act n 7 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2.rev.rev, p.1.rev)
  rw [Fin.rev_rev]

theorem p386_am_7_0 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 0) p = p386_act n 7 (p386_act n 0 p) := by
  show ((p.1, p.2.rev) : Fin n × Fin n) = (p.1, p.2.rev)
  rfl

theorem p386_am_7_1 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 1) p = p386_act n 7 (p386_act n 1 p) := by
  show ((p.2, p.1) : Fin n × Fin n) = (p.2, p.1.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_7_2 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 2) p = p386_act n 7 (p386_act n 2 p) := by
  show ((p.1.rev, p.2) : Fin n × Fin n) = (p.1.rev, p.2.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_7_3 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 3) p = p386_act n 7 (p386_act n 3 p) := by
  show ((p.2.rev, p.1.rev) : Fin n × Fin n) = (p.2.rev, p.1.rev)
  rfl

theorem p386_am_7_4 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 4) p = p386_act n 7 (p386_act n 4 p) := by
  show ((p.2, p.1.rev) : Fin n × Fin n) = (p.2, p.1.rev)
  rfl

theorem p386_am_7_5 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 5) p = p386_act n 7 (p386_act n 5 p) := by
  show ((p.1.rev, p.2.rev) : Fin n × Fin n) = (p.1.rev, p.2.rev)
  rfl

theorem p386_am_7_6 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 6) p = p386_act n 7 (p386_act n 6 p) := by
  show ((p.2.rev, p.1) : Fin n × Fin n) = (p.2.rev, p.1.rev.rev)
  rw [Fin.rev_rev]

theorem p386_am_7_7 (n : ℕ) (p : Fin n × Fin n) :
    p386_act n (p386_mul 7 7) p = p386_act n 7 (p386_act n 7 p) := by
  show ((p.1, p.2) : Fin n × Fin n) = (p.1, p.2.rev.rev)
  rw [Fin.rev_rev]

/-- The symmetries compose according to the table. -/
theorem p386_act_mul (n : ℕ) (g h : Fin 8) (p : Fin n × Fin n) :
    p386_act n (p386_mul g h) p = p386_act n g (p386_act n h p) :=
  p386_fin8 (fun g => ∀ (h : Fin 8) (p : Fin n × Fin n),
      p386_act n (p386_mul g h) p = p386_act n g (p386_act n h p))

    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 0 h) p = p386_act n 0 (p386_act n h p))
      (p386_am_0_0 n) (p386_am_0_1 n) (p386_am_0_2 n) (p386_am_0_3 n) (p386_am_0_4 n) (p386_am_0_5 n) (p386_am_0_6 n) (p386_am_0_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 1 h) p = p386_act n 1 (p386_act n h p))
      (p386_am_1_0 n) (p386_am_1_1 n) (p386_am_1_2 n) (p386_am_1_3 n) (p386_am_1_4 n) (p386_am_1_5 n) (p386_am_1_6 n) (p386_am_1_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 2 h) p = p386_act n 2 (p386_act n h p))
      (p386_am_2_0 n) (p386_am_2_1 n) (p386_am_2_2 n) (p386_am_2_3 n) (p386_am_2_4 n) (p386_am_2_5 n) (p386_am_2_6 n) (p386_am_2_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 3 h) p = p386_act n 3 (p386_act n h p))
      (p386_am_3_0 n) (p386_am_3_1 n) (p386_am_3_2 n) (p386_am_3_3 n) (p386_am_3_4 n) (p386_am_3_5 n) (p386_am_3_6 n) (p386_am_3_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 4 h) p = p386_act n 4 (p386_act n h p))
      (p386_am_4_0 n) (p386_am_4_1 n) (p386_am_4_2 n) (p386_am_4_3 n) (p386_am_4_4 n) (p386_am_4_5 n) (p386_am_4_6 n) (p386_am_4_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 5 h) p = p386_act n 5 (p386_act n h p))
      (p386_am_5_0 n) (p386_am_5_1 n) (p386_am_5_2 n) (p386_am_5_3 n) (p386_am_5_4 n) (p386_am_5_5 n) (p386_am_5_6 n) (p386_am_5_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 6 h) p = p386_act n 6 (p386_act n h p))
      (p386_am_6_0 n) (p386_am_6_1 n) (p386_am_6_2 n) (p386_am_6_3 n) (p386_am_6_4 n) (p386_am_6_5 n) (p386_am_6_6 n) (p386_am_6_7 n) h)
    (fun h => p386_fin8 (fun h => ∀ p : Fin n × Fin n,
        p386_act n (p386_mul 7 h) p = p386_act n 7 (p386_act n h p))
      (p386_am_7_0 n) (p386_am_7_1 n) (p386_am_7_2 n) (p386_am_7_3 n) (p386_am_7_4 n) (p386_am_7_5 n) (p386_am_7_6 n) (p386_am_7_7 n) h)
    g h p

theorem p386_act_inj (n : ℕ) (g : Fin 8) : Function.Injective (p386_act n g) := by
  intro p q h
  have h2 := congrArg (p386_act n (p386_inv g)) h
  rw [← p386_act_mul, ← p386_act_mul, p386_inv_mul g, p386_act_0] at h2
  exact h2

theorem p386_adm_0 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 0)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_0]
  simp only [Fin.ext_iff] at h ⊢
  omega

theorem p386_adm_1 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 1)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_1]
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

theorem p386_adm_2 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 2)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_2]
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

theorem p386_adm_3 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 3)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_3]
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

theorem p386_adm_4 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 4)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_4]
  simp only [Fin.ext_iff] at h ⊢
  omega

theorem p386_adm_5 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 5)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_5]
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

theorem p386_adm_6 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 6)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_6]
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

theorem p386_adm_7 (n : ℕ) (s : Finset (Fin n × Fin n)) (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n 7)) := by
  intro p hp q hq r hr hne
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr
  have h := hs p0 hp0 q0 hq0 r0 hr0 (fun e => hne (by rw [e]))
  have b1 := p0.1.isLt
  have b2 := p0.2.isLt
  have b3 := q0.1.isLt
  have b4 := q0.2.isLt
  have b5 := r0.1.isLt
  have b6 := r0.2.isLt
  rw [p386_act_7]
  simp only [Fin.ext_iff, Fin.val_rev] at h ⊢
  omega

theorem p386_adm (n : ℕ) (g : Fin 8) (s : Finset (Fin n × Fin n))
    (hs : OMA.S_oeis_a296999.Admissible s) :
    OMA.S_oeis_a296999.Admissible (s.image (p386_act n g)) :=
  p386_fin8 (fun g => OMA.S_oeis_a296999.Admissible (s.image (p386_act n g)))
    (p386_adm_0 n s hs) (p386_adm_1 n s hs) (p386_adm_2 n s hs) (p386_adm_3 n s hs) (p386_adm_4 n s hs) (p386_adm_5 n s hs) (p386_adm_6 n s hs) (p386_adm_7 n s hs) g


/-! ### The orbit-counting lemma for a finite group acting on a type, on an invariant finite set -/

theorem p386_stab_fiber {G β : Type} [Group G] [Fintype G] [DecidableEq β] (φ : G → β → β)
    (h1 : ∀ x : β, φ 1 x = x) (hm : ∀ (g h : G) (x : β), φ (g * h) x = φ g (φ h x)) (y : β)
    (h : G) :
    (Finset.univ.filter fun g : G => φ g y = φ h y).card =
      (Finset.univ.filter fun g : G => φ g y = y).card := by
  refine Finset.card_bij' (fun g _ => h⁻¹ * g) (fun g _ => h * g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ _, by rw [hm, hg.2, ← hm, inv_mul_cancel, h1]⟩
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨Finset.mem_univ _, by rw [hm, hg.2]⟩
  · intro g _
    exact mul_inv_cancel_left h g
  · intro g _
    exact inv_mul_cancel_left h g

theorem p386_orbit_stab {G β : Type} [Group G] [Fintype G] [DecidableEq β] (φ : G → β → β)
    (h1 : ∀ x : β, φ 1 x = x) (hm : ∀ (g h : G) (x : β), φ (g * h) x = φ g (φ h x)) (y : β) :
    (Finset.univ.image fun g : G => φ g y).card *
      (Finset.univ.filter fun g : G => φ g y = y).card = Fintype.card G := by
  have H := Finset.card_eq_sum_card_image (fun g : G => φ g y) Finset.univ
  have hc : ∀ z ∈ Finset.univ.image (fun g : G => φ g y),
      (Finset.univ.filter fun g : G => φ g y = z).card =
        (Finset.univ.filter fun g : G => φ g y = y).card := by
    intro z hz
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
    exact p386_stab_fiber φ h1 hm y h
  rw [Finset.sum_const_nat hc, Finset.card_univ] at H
  exact H.symm

theorem p386_orbit_eq {G β : Type} [Group G] [Fintype G] [DecidableEq β] (φ : G → β → β)
    (hm : ∀ (g h : G) (x : β), φ (g * h) x = φ g (φ h x)) (y : β) (h : G) :
    (Finset.univ.image fun g : G => φ g (φ h y)) = Finset.univ.image fun g : G => φ g y := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g * h, hm g h y⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g * h⁻¹, by rw [← hm, inv_mul_cancel_right]⟩

/-- The lemma that is not Burnside's, for an invariant finite set `Y`. -/
theorem p386_burnside {G β : Type} [Group G] [Fintype G] [DecidableEq β] (φ : G → β → β)
    (h1 : ∀ x : β, φ 1 x = x) (hm : ∀ (g h : G) (x : β), φ (g * h) x = φ g (φ h x))
    (Y : Finset β) (hY : ∀ (g : G), ∀ y ∈ Y, φ g y ∈ Y) :
    ∑ g : G, (Y.filter fun y => φ g y = y).card =
      Fintype.card G * (Y.image fun y => Finset.univ.image fun g : G => φ g y).card := by
  have hswap : ∑ g : G, (Y.filter fun y => φ g y = y).card =
      ∑ y ∈ Y, (Finset.univ.filter fun g : G => φ g y = y).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have key : ∀ O ∈ Y.image (fun y => Finset.univ.image fun g : G => φ g y),
      ∑ y ∈ Y.filter (fun y => (Finset.univ.image fun g : G => φ g y) = O),
        (Finset.univ.filter fun g : G => φ g y = y).card = Fintype.card G := by
    intro O hO
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hO
    have hfil : (Y.filter fun y => (Finset.univ.image fun g : G => φ g y) =
        Finset.univ.image fun g : G => φ g y0) = Finset.univ.image fun g : G => φ g y0 := by
      ext z
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, hz⟩
        rw [← hz]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h1 z⟩
      · intro hz
        obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨hY h y0 hy0, p386_orbit_eq φ hm y0 h⟩
    rw [hfil]
    have hc : ∀ z ∈ Finset.univ.image (fun g : G => φ g y0),
        (Finset.univ.filter fun g : G => φ g z = z).card =
          (Finset.univ.filter fun g : G => φ g y0 = y0).card := by
      intro z hz
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
      have e1 := p386_orbit_stab φ h1 hm (φ h y0)
      have e2 := p386_orbit_stab φ h1 hm y0
      rw [p386_orbit_eq φ hm y0 h] at e1
      have hpos : 0 < (Finset.univ.image fun g : G => φ g y0).card :=
        Finset.card_pos.mpr ⟨φ 1 y0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact Nat.eq_of_mul_eq_mul_left hpos (e1.trans e2.symm)
    rw [Finset.sum_const_nat hc]
    exact p386_orbit_stab φ h1 hm y0
  rw [hswap, ← Finset.sum_fiberwise_of_maps_to
    (g := fun y => Finset.univ.image fun g : G => φ g y)
    (t := Y.image fun y => Finset.univ.image fun g : G => φ g y)
    (fun y hy => Finset.mem_image_of_mem _ hy), Finset.sum_const_nat key, mul_comm]

/-! ### Application to the admissible placements -/

/-- The admissible placements of 4 points. -/
def p386_X (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter OMA.S_oeis_a296999.Admissible

/-- The number of admissible placements fixed by the `k`-th symmetry. -/
def p386_fix (n : ℕ) (k : Fin 8) : ℕ :=
  ((p386_X n).filter fun s => s.image (p386_act n k) = s).card

theorem p386_orbit_eq_image (n : ℕ) (s : Finset (Fin n × Fin n)) :
    OMA.S_oeis_a296999.orbit s = Finset.univ.image fun g : p386_G => s.image (p386_act n g) := by
  unfold OMA.S_oeis_a296999.orbit
  ext t
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨(⟨i, hi⟩ : Fin 8), rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨p386_act n g, List.getElem_mem _, rfl⟩

theorem p386_X_inv (n : ℕ) (g : p386_G) (s : Finset (Fin n × Fin n)) (hs : s ∈ p386_X n) :
    s.image (p386_act n g) ∈ p386_X n := by
  unfold p386_X at hs ⊢
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
  exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ (p386_act_inj n g)]; exact hs.1.2⟩,
    p386_adm n g s hs.2⟩

/-- Eight times the number of classes is the sum of the eight fixed-set counts. -/
theorem p386_burnside_a (n : ℕ) :
    ∑ k : Fin 8, p386_fix n k = 8 * ((p386_X n).image OMA.S_oeis_a296999.orbit).card := by
  have h := p386_burnside (G := p386_G) (fun g s => s.image (p386_act n g))
    (fun s => by
      show s.image (p386_act n 0) = s
      rw [p386_act_0]
      exact Finset.image_id')
    (fun g h s => by
      show s.image (p386_act n (p386_mul g h)) = (s.image (p386_act n h)).image (p386_act n g)
      rw [Finset.image_image]
      congr 1
      funext p
      exact p386_act_mul n g h p)
    (p386_X n) (fun g s hs => p386_X_inv n g s hs)
  have hcard : Fintype.card p386_G = 8 := Fintype.card_fin 8
  rw [hcard] at h
  have himg : (p386_X n).image OMA.S_oeis_a296999.orbit =
      (p386_X n).image fun s => Finset.univ.image fun g : p386_G => s.image (p386_act n g) :=
    Finset.image_congr (fun s _ => p386_orbit_eq_image n s)
  rw [himg, ← h]
  rfl

/-! ### Conjugate symmetries fix equally many placements -/

theorem p386_img_mul (n : ℕ) (g h : Fin 8) (s : Finset (Fin n × Fin n)) :
    (s.image (p386_act n h)).image (p386_act n g) = s.image (p386_act n (p386_mul g h)) := by
  rw [Finset.image_image]
  congr 1
  funext p
  exact (p386_act_mul n g h p).symm

theorem p386_img_one (n : ℕ) (s : Finset (Fin n × Fin n)) : s.image (p386_act n 0) = s := by
  rw [p386_act_0]
  exact Finset.image_id'

theorem p386_conj1 : ∀ g h : Fin 8,
    p386_mul (p386_mul (p386_mul h g) (p386_inv h)) h = p386_mul h g := by decide +kernel

theorem p386_conj2 : ∀ g h : Fin 8,
    p386_mul (p386_inv h) (p386_mul (p386_mul h g) (p386_inv h)) = p386_mul g (p386_inv h) := by
  decide +kernel

theorem p386_mul_inv : ∀ h : Fin 8, p386_mul h (p386_inv h) = 0 := by decide +kernel

/-- Conjugate symmetries have equally many fixed admissible placements. -/
theorem p386_fix_conj (n : ℕ) (g h : Fin 8) :
    p386_fix n (p386_mul (p386_mul h g) (p386_inv h)) = p386_fix n g := by
  unfold p386_fix
  symm
  refine Finset.card_bij' (fun s _ => s.image (p386_act n h))
    (fun s _ => s.image (p386_act n (p386_inv h))) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨p386_X_inv n h s hs.1, ?_⟩
    rw [p386_img_mul, p386_conj1, ← p386_img_mul, hs.2]
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨p386_X_inv n (p386_inv h) t ht.1, ?_⟩
    rw [p386_img_mul, ← p386_conj2, ← p386_img_mul, ht.2]
  · intro s _
    show (s.image (p386_act n h)).image (p386_act n (p386_inv h)) = s
    rw [p386_img_mul, p386_inv_mul, p386_img_one]
  · intro t _
    show (t.image (p386_act n (p386_inv h))).image (p386_act n h) = t
    rw [p386_img_mul, p386_mul_inv, p386_img_one]

theorem p386_fix_3 (n : ℕ) : p386_fix n 3 = p386_fix n 1 := p386_fix_conj n 1 4

theorem p386_fix_6 (n : ℕ) : p386_fix n 6 = p386_fix n 4 := p386_fix_conj n 4 1

theorem p386_fix_7 (n : ℕ) : p386_fix n 7 = p386_fix n 5 := p386_fix_conj n 5 1

theorem p386_a_eq (n : ℕ) :
    OMA.S_oeis_a296999.a n = (((p386_X n).image OMA.S_oeis_a296999.orbit).card : ℚ) := rfl

/-! ### Sets invariant under an involution -/

/-- `σ` is an involution with fixed-point set `F`, and `A` contains exactly one point of each
two-element cycle. -/
def p386_InvData {P : Type} (σ : P → P) (F A : Finset P) : Prop :=
  (∀ p, σ (σ p) = p) ∧ (∀ p, p ∈ F ∨ p ∈ A ∨ σ p ∈ A) ∧ (∀ p ∈ F, σ p = p) ∧
    (∀ p ∈ A, σ p ∉ A) ∧ (∀ p ∈ A, p ∉ F)

/-- The invariant set built from fixed points `D` and cycle representatives `U`. -/
def p386_Phi {P : Type} [DecidableEq P] (σ : P → P) (D U : Finset P) : Finset P :=
  D ∪ (U ∪ U.image σ)

theorem p386_mem_Phi {P : Type} [DecidableEq P] (σ : P → P) (D U : Finset P) (p : P) :
    p ∈ p386_Phi σ D U ↔ p ∈ D ∨ p ∈ U ∨ ∃ q ∈ U, σ q = p := by
  unfold p386_Phi
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image]

theorem p386_inv_of_step {P : Type} [DecidableEq P] (σ : P → P) (hs : ∀ p, σ (σ p) = p)
    (S : Finset P) (h : ∀ p ∈ S, σ p ∈ S) : S.image σ = S := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact h y hy
  · intro hx
    exact ⟨σ x, h x hx, hs x⟩

theorem p386_step_of_inv {P : Type} [DecidableEq P] (σ : P → P) (S : Finset P)
    (h : S.image σ = S) : ∀ p ∈ S, σ p ∈ S := by
  intro p hp
  have h1 := Finset.mem_image_of_mem σ hp
  rw [h] at h1
  exact h1

theorem p386_Phi_inter_F {P : Type} [DecidableEq P] (σ : P → P) (F A D U : Finset P)
    (h : p386_InvData σ F A) (hD : D ⊆ F) (hU : U ⊆ A) : p386_Phi σ D U ∩ F = D := by
  obtain ⟨hs, _, hF, hA, hAF⟩ := h
  ext p
  rw [Finset.mem_inter, p386_mem_Phi]
  constructor
  · rintro ⟨h1 | h1 | ⟨q, hq, rfl⟩, h2⟩
    · exact h1
    · exact absurd h2 (hAF p (hU h1))
    · exfalso
      have h3 := hF _ h2
      rw [hs] at h3
      have h4 := hA q (hU hq)
      rw [← h3] at h4
      exact h4 (hU hq)
  · intro h1
    exact ⟨Or.inl h1, hD h1⟩

theorem p386_Phi_inter_A {P : Type} [DecidableEq P] (σ : P → P) (F A D U : Finset P)
    (h : p386_InvData σ F A) (hD : D ⊆ F) (hU : U ⊆ A) : p386_Phi σ D U ∩ A = U := by
  obtain ⟨_, _, _, hA, hAF⟩ := h
  ext p
  rw [Finset.mem_inter, p386_mem_Phi]
  constructor
  · rintro ⟨h1 | h1 | ⟨q, hq, rfl⟩, h2⟩
    · exact absurd (hD h1) (hAF p h2)
    · exact h1
    · exact absurd h2 (hA q (hU hq))
  · intro h1
    exact ⟨Or.inr (Or.inl h1), hU h1⟩

theorem p386_Phi_step {P : Type} [DecidableEq P] (σ : P → P) (F A D U : Finset P)
    (h : p386_InvData σ F A) (hD : D ⊆ F) : ∀ p ∈ p386_Phi σ D U, σ p ∈ p386_Phi σ D U := by
  obtain ⟨hs, _, hF, _, _⟩ := h
  intro p hp
  rw [p386_mem_Phi] at hp ⊢
  rcases hp with h1 | h1 | ⟨q, hq, rfl⟩
  · left
    rw [hF p (hD h1)]
    exact h1
  · right
    right
    exact ⟨p, h1, rfl⟩
  · right
    left
    rw [hs]
    exact hq

/-- An invariant set is rebuilt from its fixed points and its cycle representatives. -/
theorem p386_Phi_inter {P : Type} [DecidableEq P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) (S : Finset P) (hS : S.image σ = S) :
    p386_Phi σ (S ∩ F) (S ∩ A) = S := by
  obtain ⟨hs, hc, _, _, _⟩ := h
  have hst := p386_step_of_inv σ S hS
  ext p
  rw [p386_mem_Phi]
  constructor
  · rintro (h1 | h1 | ⟨q, hq, rfl⟩)
    · exact (Finset.mem_inter.mp h1).1
    · exact (Finset.mem_inter.mp h1).1
    · exact hst q (Finset.mem_inter.mp hq).1
  · intro hp
    rcases hc p with h1 | h1 | h1
    · exact Or.inl (Finset.mem_inter.mpr ⟨hp, h1⟩)
    · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hp, h1⟩))
    · exact Or.inr (Or.inr ⟨σ p, Finset.mem_inter.mpr ⟨hst p hp, h1⟩, hs p⟩)

theorem p386_Phi_card {P : Type} [DecidableEq P] (σ : P → P) (F A D U : Finset P)
    (h : p386_InvData σ F A) (hD : D ⊆ F) (hU : U ⊆ A) :
    (p386_Phi σ D U).card = D.card + 2 * U.card := by
  obtain ⟨hs, _, hF, hA, hAF⟩ := h
  have hinj : Function.Injective σ := by
    intro x y hxy
    have h1 := congrArg σ hxy
    rw [hs, hs] at h1
    exact h1
  have d1 : Disjoint U (U.image σ) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
    exact hA q (hU hq) (hU hp)
  have d2 : Disjoint D (U ∪ U.image σ) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rcases Finset.mem_union.mp hp' with h1 | h1
    · exact hAF p (hU h1) (hD hp)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
      have h3 := hF _ (hD hp)
      rw [hs] at h3
      have h4 := hA q (hU hq)
      rw [← h3] at h4
      exact h4 (hU hq)
  unfold p386_Phi
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    Finset.card_image_of_injective U hinj]
  omega

theorem p386_inv_card {P : Type} [DecidableEq P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) (S : Finset P) (hS : S.image σ = S) :
    S.card = (S ∩ F).card + 2 * (S ∩ A).card := by
  have h1 := p386_Phi_card σ F A (S ∩ F) (S ∩ A) h Finset.inter_subset_right
    Finset.inter_subset_right
  rw [p386_Phi_inter σ F A h S hS] at h1
  exact h1

theorem p386_dom_card {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) : Fintype.card P = F.card + 2 * A.card := by
  have h1 := p386_inv_card σ F A h Finset.univ
    (p386_inv_of_step σ h.1 _ (fun p _ => Finset.mem_univ _))
  rw [Finset.univ_inter, Finset.univ_inter, Finset.card_univ] at h1
  exact h1

/-- The invariant sets with `m` fixed points and `k` two-element cycles. -/
def p386_J {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P) (m k : ℕ) :
    Finset (Finset P) :=
  (Finset.univ : Finset (Finset P)).filter fun S =>
    S.image σ = S ∧ (S ∩ F).card = m ∧ (S ∩ A).card = k

theorem p386_mem_J {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (m k : ℕ) (S : Finset P) : S ∈ p386_J σ F A m k ↔
      S.image σ = S ∧ (S ∩ F).card = m ∧ (S ∩ A).card = k := by
  unfold p386_J
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_J_card {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) (m k : ℕ) :
    (p386_J σ F A m k).card = F.card.choose m * A.card.choose k := by
  rw [← Finset.card_powersetCard m F, ← Finset.card_powersetCard k A, ← Finset.card_product]
  symm
  refine Finset.card_bij' (fun x _ => p386_Phi σ x.1 x.2) (fun S _ => (S ∩ F, S ∩ A))
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hD, hDc⟩, hU, hUc⟩ := hx
    rw [p386_mem_J]
    refine ⟨p386_inv_of_step σ h.1 _ (p386_Phi_step σ F A x.1 x.2 h hD), ?_, ?_⟩
    · rw [p386_Phi_inter_F σ F A x.1 x.2 h hD hU]
      exact hDc
    · rw [p386_Phi_inter_A σ F A x.1 x.2 h hD hU]
      exact hUc
  · intro S hS
    rw [p386_mem_J] at hS
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨⟨Finset.inter_subset_right, hS.2.1⟩, Finset.inter_subset_right, hS.2.2⟩
  · intro x hx
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hD, _⟩, hU, _⟩ := hx
    show (p386_Phi σ x.1 x.2 ∩ F, p386_Phi σ x.1 x.2 ∩ A) = x
    rw [p386_Phi_inter_F σ F A x.1 x.2 h hD hU, p386_Phi_inter_A σ F A x.1 x.2 h hD hU]
  · intro S hS
    rw [p386_mem_J] at hS
    exact p386_Phi_inter σ F A h S hS.1

/-- The invariant 4-sets split by the number of two-element cycles. -/
theorem p386_inv4_eq {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) :
    (((Finset.univ : Finset P).powersetCard 4).filter fun S => S.image σ = S) =
      p386_J σ F A 4 0 ∪ (p386_J σ F A 2 1 ∪ p386_J σ F A 0 2) := by
  ext S
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, Finset.mem_union,
    p386_mem_J, p386_mem_J, p386_mem_J]
  constructor
  · rintro ⟨⟨_, hc⟩, hS⟩
    have h0 := p386_inv_card σ F A h S hS
    have h1 : ((S ∩ F).card = 4 ∧ (S ∩ A).card = 0) ∨ ((S ∩ F).card = 2 ∧ (S ∩ A).card = 1) ∨
        ((S ∩ F).card = 0 ∧ (S ∩ A).card = 2) := by omega
    rcases h1 with h1 | h1 | h1
    · exact Or.inl ⟨hS, h1⟩
    · exact Or.inr (Or.inl ⟨hS, h1⟩)
    · exact Or.inr (Or.inr ⟨hS, h1⟩)
  · rintro (⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩ | ⟨hS, h1, h2⟩)
    all_goals
      have h0 := p386_inv_card σ F A h S hS
      exact ⟨⟨Finset.subset_univ _, by omega⟩, hS⟩

/-- The number of invariant 4-sets. -/
theorem p386_inv_count {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) :
    (((Finset.univ : Finset P).powersetCard 4).filter fun S => S.image σ = S).card =
      F.card.choose 4 + F.card.choose 2 * A.card + A.card.choose 2 := by
  have d1 : Disjoint (p386_J σ F A 2 1) (p386_J σ F A 0 2) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [p386_mem_J] at h1 h2
    have a1 := h1.2.1
    have a2 := h2.2.1
    omega
  have d2 : Disjoint (p386_J σ F A 4 0) (p386_J σ F A 2 1 ∪ p386_J σ F A 0 2) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_union, p386_mem_J, p386_mem_J] at h2
    rw [p386_mem_J] at h1
    have a1 := h1.2.1
    rcases h2 with h2 | h2
    · have a2 := h2.2.1
      omega
    · have a2 := h2.2.1
      omega
  rw [p386_inv4_eq σ F A h, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    p386_J_card σ F A h, p386_J_card σ F A h, p386_J_card σ F A h, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_zero_right]
  ring

/-- A placement with at most two points on every row and every column is admissible. -/
theorem p386_adm_of_le2 (n : ℕ) (S : Finset (Fin n × Fin n))
    (h1 : ∀ a, (S.filter fun p => p.1 = a).card ≤ 2)
    (h2 : ∀ a, (S.filter fun p => p.2 = a).card ≤ 2) : OMA.S_oeis_a296999.Admissible S := by
  intro p hp q hq r hr hne
  have hne' : ¬ (p.1.val = r.1.val ∧ p.2.val = r.2.val) :=
    fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  constructor
  · rintro ⟨e1, e2, e3⟩
    have e1' := congrArg Fin.val e1
    have e2' := congrArg Fin.val e2
    have a1 : ¬ (p.1.val = q.1.val ∧ p.2.val = q.2.val) := by omega
    have a2 : ¬ (q.1.val = r.1.val ∧ q.2.val = r.2.val) := by omega
    have hpq : p ≠ q := fun h => a1 ⟨by rw [h], by rw [h]⟩
    have hqr : q ≠ r := fun h => a2 ⟨by rw [h], by rw [h]⟩
    have h3 : 2 < (S.filter fun x => x.1 = q.1).card :=
      Finset.two_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, e1⟩, q, Finset.mem_filter.mpr ⟨hq, rfl⟩,
        r, Finset.mem_filter.mpr ⟨hr, e2⟩, hpq, hne, hqr⟩
    have h4 := h1 q.1
    omega
  · rintro ⟨e1, e2, e3⟩
    have e1' := congrArg Fin.val e1
    have e2' := congrArg Fin.val e2
    have a1 : ¬ (p.1.val = q.1.val ∧ p.2.val = q.2.val) := by omega
    have a2 : ¬ (q.1.val = r.1.val ∧ q.2.val = r.2.val) := by omega
    have hpq : p ≠ q := fun h => a1 ⟨by rw [h], by rw [h]⟩
    have hqr : q ≠ r := fun h => a2 ⟨by rw [h], by rw [h]⟩
    have h3 : 2 < (S.filter fun x => x.2 = q.2).card :=
      Finset.two_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, e1⟩, q, Finset.mem_filter.mpr ⟨hq, rfl⟩,
        r, Finset.mem_filter.mpr ⟨hr, e2⟩, hpq, hne, hqr⟩
    have h4 := h2 q.2
    omega

/-- The count of the placements fixed by a symmetry, as a filter of the invariant 4-sets. -/
theorem p386_fix_eq (n : ℕ) (k : Fin 8) : p386_fix n k =
    ((((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter
      fun S => S.image (p386_act n k) = S).filter OMA.S_oeis_a296999.Admissible).card := by
  unfold p386_fix p386_X
  exact congrArg Finset.card (Finset.filter_comm _ _ _)

/-! ### C1: the quarter turn fixes `n * n / 4` admissible placements -/

/-- The quarter turn `(i, j) ↦ (j, n - 1 - i)`. -/
def p386_rho (n : ℕ) (p : Fin n × Fin n) : Fin n × Fin n := (p.2, p.1.rev)

theorem p386_rho_eq (n : ℕ) : p386_act n 1 = p386_rho n := rfl

theorem p386_rho4 (n : ℕ) (p : Fin n × Fin n) :
    p386_rho n (p386_rho n (p386_rho n (p386_rho n p))) = p := by
  unfold p386_rho
  simp only [Fin.rev_rev]

/-- The cycle of `p` under the quarter turn. -/
def p386_cyc (n : ℕ) (p : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {p, p386_rho n p, p386_rho n (p386_rho n p), p386_rho n (p386_rho n (p386_rho n p))}

theorem p386_mem_cyc (n : ℕ) (p x : Fin n × Fin n) : x ∈ p386_cyc n p ↔
    (x.1.val = p.1.val ∧ x.2.val = p.2.val) ∨ (x.1.val = p.2.val ∧ x.2.val = n - (p.1.val + 1)) ∨
    (x.1.val = n - (p.1.val + 1) ∧ x.2.val = n - (p.2.val + 1)) ∨
    (x.1.val = n - (p.2.val + 1) ∧ x.2.val = p.1.val) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold p386_cyc p386_rho
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
  omega

theorem p386_self_mem_cyc (n : ℕ) (p : Fin n × Fin n) : p ∈ p386_cyc n p := by
  unfold p386_cyc
  exact Finset.mem_insert_self _ _

theorem p386_rho_mem_cyc (n : ℕ) (p x : Fin n × Fin n) (hx : x ∈ p386_cyc n p) :
    p386_rho n x ∈ p386_cyc n p := by
  unfold p386_cyc at hx ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · left; exact p386_rho4 n p

theorem p386_cyc_inv (n : ℕ) (p : Fin n × Fin n) :
    (p386_cyc n p).image (p386_rho n) = p386_cyc n p := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact p386_rho_mem_cyc n p y hy
  · intro hx
    exact ⟨p386_rho n (p386_rho n (p386_rho n x)),
      p386_rho_mem_cyc n p _ (p386_rho_mem_cyc n p _ (p386_rho_mem_cyc n p _ hx)), p386_rho4 n x⟩

/-- A cycle of a point other than the centre has four points. -/
theorem p386_cyc_card (n : ℕ) (p : Fin n × Fin n)
    (hc : ¬ (2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n)) : (p386_cyc n p).card = 4 := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have a1 : p ∉ ({p386_rho n p, p386_rho n (p386_rho n p),
      p386_rho n (p386_rho n (p386_rho n p))} : Finset (Fin n × Fin n)) := by
    unfold p386_rho
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  have a2 : p386_rho n p ∉ ({p386_rho n (p386_rho n p),
      p386_rho n (p386_rho n (p386_rho n p))} : Finset (Fin n × Fin n)) := by
    unfold p386_rho
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  have a3 : p386_rho n (p386_rho n p) ∉
      ({p386_rho n (p386_rho n (p386_rho n p))} : Finset (Fin n × Fin n)) := by
    unfold p386_rho
    simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  unfold p386_cyc
  rw [Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_insert_of_notMem a3, Finset.card_singleton]

/-- A cycle is admissible. -/
theorem p386_cyc_adm (n : ℕ) (p : Fin n × Fin n) :
    OMA.S_oeis_a296999.Admissible (p386_cyc n p) := by
  intro x hx y hy z hz hne
  rw [p386_mem_cyc] at hx hy hz
  have hne' : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val) :=
    fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  simp only [Fin.ext_iff]
  omega

/-- The admissible placements fixed by the quarter turn. -/
def p386_F1 (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (p386_X n).filter fun s => s.image (p386_act n 1) = s

theorem p386_mem_F1 (n : ℕ) (S : Finset (Fin n × Fin n)) : S ∈ p386_F1 n ↔
    (S.card = 4 ∧ OMA.S_oeis_a296999.Admissible S) ∧ S.image (p386_rho n) = S := by
  unfold p386_F1 p386_X
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard, p386_rho_eq]
  simp only [Finset.subset_univ, true_and]

theorem p386_cyc_mem_F1 (n : ℕ) (p : Fin n × Fin n)
    (hc : ¬ (2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n)) : p386_cyc n p ∈ p386_F1 n := by
  rw [p386_mem_F1]
  exact ⟨⟨p386_cyc_card n p hc, p386_cyc_adm n p⟩, p386_cyc_inv n p⟩

/-- A fixed placement is the cycle of each of its points other than the centre. -/
theorem p386_F1_eq_cyc (n : ℕ) (S : Finset (Fin n × Fin n)) (hS : S ∈ p386_F1 n)
    (p : Fin n × Fin n) (hp : p ∈ S) (hc : ¬ (2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n)) :
    p386_cyc n p = S := by
  rw [p386_mem_F1] at hS
  obtain ⟨⟨hcard, _⟩, hinv⟩ := hS
  have hstep : ∀ x ∈ S, p386_rho n x ∈ S := by
    intro x hx
    have h := Finset.mem_image_of_mem (p386_rho n) hx
    rw [hinv] at h
    exact h
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, p386_cyc_card n p hc])
  intro x hx
  unfold p386_cyc at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [hp, hstep _ hp, hstep _ (hstep _ hp), hstep _ (hstep _ (hstep _ hp))]

/-- The centre lies in no fixed placement. -/
theorem p386_centre_false (n : ℕ) (S : Finset (Fin n × Fin n)) (hS : S ∈ p386_F1 n)
    (p : Fin n × Fin n) (hp : p ∈ S) (hc : 2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n) : False := by
  have hcard : S.card = 4 := ((p386_mem_F1 n S).mp hS).1.1
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) p
  have hqc : ¬ (2 * q.1.val + 1 = n ∧ 2 * q.2.val + 1 = n) := by
    intro hq'
    exact hqp (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hS2 := p386_F1_eq_cyc n S hS q hq hqc
  rw [← hS2, p386_mem_cyc] at hp
  have h1 := q.1.isLt
  have h2 := q.2.isLt
  omega

/-- The number of centres is `n % 2`. -/
theorem p386_centre_card (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n =>
      2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n).card = n % 2 := by
  rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
  · have h : (Finset.univ.filter fun p : Fin (2 * c) × Fin (2 * c) =>
        2 * p.1.val + 1 = 2 * c ∧ 2 * p.2.val + 1 = 2 * c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p _ h => by omega)
    rw [h, Finset.card_empty]
    omega
  · have h : (Finset.univ.filter fun p : Fin (2 * c + 1) × Fin (2 * c + 1) =>
        2 * p.1.val + 1 = 2 * c + 1 ∧ 2 * p.2.val + 1 = 2 * c + 1) =
        {((⟨c, by omega⟩ : Fin (2 * c + 1)), (⟨c, by omega⟩ : Fin (2 * c + 1)))} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      simp only [Finset.mem_univ, true_and]
      omega
    rw [h, Finset.card_singleton]
    omega

/-- Every point other than the centre lies in exactly one fixed placement. -/
theorem p386_F1_point (n : ℕ) (p : Fin n × Fin n) :
    ((p386_F1 n).filter fun S => p ∈ S).card =
      if ¬ (2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n) then 1 else 0 := by
  by_cases hc : 2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n
  · rw [if_neg (not_not.mpr hc), Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr (fun S hS hpS => p386_centre_false n S hS p hpS hc)
  · rw [if_pos hc]
    have h : ((p386_F1 n).filter fun S => p ∈ S) = {p386_cyc n p} := by
      ext S
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hS, hpS⟩
        exact (p386_F1_eq_cyc n S hS p hpS hc).symm
      · rintro rfl
        exact ⟨p386_cyc_mem_F1 n p hc, p386_self_mem_cyc n p⟩
    rw [h, Finset.card_singleton]

theorem p386_C1_key (n : ℕ) : 4 * (p386_F1 n).card + n % 2 = n * n := by
  have h4 : ∑ S ∈ p386_F1 n, S.card = (p386_F1 n).card * 4 :=
    Finset.sum_const_nat (fun S hS => ((p386_mem_F1 n S).mp hS).1.1)
  have hsum : ∑ S ∈ p386_F1 n, S.card =
      ∑ p : Fin n × Fin n, ((p386_F1 n).filter fun S => p ∈ S).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcnt : ∑ p : Fin n × Fin n, ((p386_F1 n).filter fun S => p ∈ S).card =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        ¬ (2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun p _ => p386_F1_point n p)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
    (fun p : Fin n × Fin n => 2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n)
  rw [p386_centre_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
  rw [hsum, hcnt] at h4
  omega

/-- (C1) The quarter turn fixes `n * n / 4` admissible placements. -/
theorem p386_C1 (n : ℕ) : p386_fix n 1 = n * n / 4 := by
  have h := p386_C1_key n
  have e : p386_fix n 1 = (p386_F1 n).card := rfl
  omega

/-! ### C4: the transposition -/

/-- The points of the main diagonal. -/
def p386_diag (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 = p.2

/-- The points above the main diagonal. -/
def p386_upper (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

theorem p386_tr_data (n : ℕ) : p386_InvData (p386_act n 4) (p386_diag n) (p386_upper n) := by
  rw [p386_act_4]
  unfold p386_InvData p386_diag p386_upper
  refine ⟨fun p => rfl, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · exact Prod.ext (Finset.mem_filter.mp hp).2.symm (Finset.mem_filter.mp hp).2
  · intro h
    exact lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp h).2
  · intro h
    exact ne_of_lt (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp h).2

theorem p386_diag_card (n : ℕ) : (p386_diag n).card = n := by
  have h : p386_diag n = Finset.univ.image (fun i : Fin n => (i, i)) := by
    unfold p386_diag
    ext p
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl h⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨Finset.mem_univ _, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1), Finset.card_univ,
    Fintype.card_fin]

theorem p386_upper_card (n : ℕ) : (p386_upper n).card = n.choose 2 := by
  have h1 := p386_dom_card _ _ _ (p386_tr_data n)
  rw [Fintype.card_prod, Fintype.card_fin, p386_diag_card] at h1
  have h2 : n * (n - 1) + n = n * n := by
    rcases n with _ | k
    · rfl
    · rw [Nat.add_sub_cancel]
      ring
  rw [Nat.choose_two_right]
  omega

/-- A 4-set invariant under the transposition has at most two points on every row. -/
theorem p386_tr_row (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (hS : ∀ p ∈ S, (p.2, p.1) ∈ S) (a : Fin n) : (S.filter fun p => p.1 = a).card ≤ 2 := by
  have hinj : Function.Injective (fun p : Fin n × Fin n => (p.2, p.1)) := by
    intro x y hxy
    rw [Prod.ext_iff] at hxy
    exact Prod.ext hxy.2 hxy.1
  have h1 : (S.filter fun p => p.1 = a).image (fun p : Fin n × Fin n => (p.2, p.1)) ⊆
      S.filter fun p => p.2 = a := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hS y hy.1, hy.2⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ hinj] at h2
  have h3 : ((S.filter fun p => p.1 = a) ∩ (S.filter fun p => p.2 = a)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx hy
    exact Prod.ext (hx.1.2.trans hy.1.2.symm) (hx.2.2.trans hy.2.2.symm)
  have h4 := Finset.card_union_add_card_inter (S.filter fun p => p.1 = a)
    (S.filter fun p => p.2 = a)
  have h5 : ((S.filter fun p => p.1 = a) ∪ (S.filter fun p => p.2 = a)).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  omega

/-- A 4-set invariant under the transposition has at most two points on every column. -/
theorem p386_tr_col (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (hS : ∀ p ∈ S, (p.2, p.1) ∈ S) (a : Fin n) : (S.filter fun p => p.2 = a).card ≤ 2 := by
  have h1 : (S.filter fun p => p.2 = a) ⊆
      (S.filter fun p => p.1 = a).image (fun p : Fin n × Fin n => (p.2, p.1)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨(x.2, x.1), Finset.mem_filter.mpr ⟨hS x hx.1, hx.2⟩, rfl⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_image_le (s := S.filter fun p => p.1 = a)
    (f := fun p : Fin n × Fin n => (p.2, p.1))
  have h4 := p386_tr_row n S hc hS a
  omega

/-- (C4) The transposition fixes `C(n,4) + C(n,2)^2 + C(C(n,2),2)` admissible placements. -/
theorem p386_C4 (n : ℕ) :
    p386_fix n 4 = n.choose 4 + n.choose 2 * n.choose 2 + (n.choose 2).choose 2 := by
  have hcnt := p386_inv_count (p386_act n 4) _ _ (p386_tr_data n)
  rw [p386_diag_card, p386_upper_card] at hcnt
  refine Eq.trans ?_ hcnt
  rw [p386_fix_eq]
  refine congrArg Finset.card (Finset.filter_true_of_mem ?_)
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  have hst : ∀ p ∈ S, (p.2, p.1) ∈ S := by
    have h := p386_step_of_inv _ S hS.2
    rw [p386_act_4] at h
    exact h
  exact p386_adm_of_le2 n S (p386_tr_row n S hS.1.2 hst) (p386_tr_col n S hS.1.2 hst)

/-! ### Invariant 4-sets made of two cycles; the split of the fixed count -/

theorem p386_J_disj1 {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P) :
    Disjoint (p386_J σ F A 2 1) (p386_J σ F A 0 2) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  rw [p386_mem_J] at h1 h2
  have a1 := h1.2.1
  have a2 := h2.2.1
  omega

theorem p386_J_disj2 {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P) :
    Disjoint (p386_J σ F A 4 0) (p386_J σ F A 2 1 ∪ p386_J σ F A 0 2) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  rw [Finset.mem_union, p386_mem_J, p386_mem_J] at h2
  rw [p386_mem_J] at h1
  have a1 := h1.2.1
  rcases h2 with h2 | h2
  · have a2 := h2.2.1
    omega
  · have a2 := h2.2.1
    omega

/-- The fixed count plus the non-admissible invariant 4-sets of the three kinds. -/
theorem p386_split (n : ℕ) (g : Fin 8) (F A : Finset (Fin n × Fin n))
    (h : p386_InvData (p386_act n g) F A) :
    p386_fix n g +
      (((p386_J (p386_act n g) F A 4 0).filter fun S => ¬ OMA.S_oeis_a296999.Admissible S).card +
      (((p386_J (p386_act n g) F A 2 1).filter fun S => ¬ OMA.S_oeis_a296999.Admissible S).card +
      ((p386_J (p386_act n g) F A 0 2).filter fun S => ¬ OMA.S_oeis_a296999.Admissible S).card)) =
      F.card.choose 4 + F.card.choose 2 * A.card + A.card.choose 2 := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := ((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter
      fun S => S.image (p386_act n g) = S) OMA.S_oeis_a296999.Admissible
  rw [p386_inv_count _ F A h, ← p386_fix_eq] at h1
  rw [p386_inv4_eq _ F A h, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (p386_J_disj2 _ F A)),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (p386_J_disj1 _ F A))] at h1
  exact h1

theorem p386_bad_zero {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) (m k : ℕ) (hm : F.card < m) (q : Finset P → Prop)
    [DecidablePred q] : ((p386_J σ F A m k).filter q).card = 0 := by
  have h1 := Finset.card_le_card (Finset.filter_subset q (p386_J σ F A m k))
  rw [p386_J_card σ F A h, Nat.choose_eq_zero_of_lt hm, zero_mul] at h1
  omega

/-- An invariant 4-set without fixed points consists of two cycles. -/
theorem p386_J02_of {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) (S : Finset P) (hc : S.card = 4) (hinv : S.image σ = S)
    (hF : ∀ p ∈ S, p ∉ F) : S ∈ p386_J σ F A 0 2 := by
  have h0 : (S ∩ F).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
    (fun p hp => hF p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2))
  have h1 := p386_inv_card σ F A h S hinv
  rw [p386_mem_J]
  exact ⟨hinv, h0, by omega⟩

/-- The points of an invariant set made of two cycles. -/
theorem p386_two {P : Type} [DecidableEq P] [Fintype P] (σ : P → P) (F A : Finset P)
    (h : p386_InvData σ F A) (S : Finset P) (hS : S ∈ p386_J σ F A 0 2) :
    ∃ u v : P, u ∈ A ∧ v ∈ A ∧ u ≠ v ∧ ∀ z, z ∈ S ↔ (z = u ∨ z = v ∨ z = σ u ∨ z = σ v) := by
  rw [p386_mem_J] at hS
  obtain ⟨hinv, hF0, hA2⟩ := hS
  obtain ⟨u, v, huv, hUV⟩ := Finset.card_eq_two.mp hA2
  have hu : u ∈ S ∩ A := by
    rw [hUV]
    exact Finset.mem_insert_self _ _
  have hv : v ∈ S ∩ A := by
    rw [hUV]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨u, v, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2, huv, fun z => ?_⟩
  have h1 := p386_Phi_inter σ F A h S hinv
  rw [Finset.card_eq_zero.mp hF0, hUV] at h1
  rw [← h1, p386_mem_Phi]
  constructor
  · rintro (h2 | h2 | ⟨q, hq, rfl⟩)
    · exact absurd h2 (Finset.notMem_empty z)
    · rcases Finset.mem_insert.mp h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h3))
    · rcases Finset.mem_insert.mp hq with h3 | h3
      · rw [h3]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [Finset.mem_singleton.mp h3]
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (h2 | h2 | h2 | h2)
    · rw [h2]
      exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
    · rw [h2]
      exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact Or.inr (Or.inr ⟨u, Finset.mem_insert_self _ _, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h2.symm⟩)

/-- A non-admissible placement contains a point midway between two others on a row or column. -/
theorem p386_not_adm (n : ℕ) (S : Finset (Fin n × Fin n))
    (hb : ¬ OMA.S_oeis_a296999.Admissible S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ r ∧
      ((p.1 = q.1 ∧ r.1 = q.1 ∧ (p.2 : ℕ) + r.2 = 2 * q.2) ∨
        (p.2 = q.2 ∧ r.2 = q.2 ∧ (p.1 : ℕ) + r.1 = 2 * q.1)) := by
  by_contra hc
  apply hb
  intro p hp q hq r hr hne
  constructor
  · intro h1
    exact hc ⟨p, hp, q, hq, r, hr, hne, Or.inl h1⟩
  · intro h1
    exact hc ⟨p, hp, q, hq, r, hr, hne, Or.inr h1⟩

/-! ### Four collinear points symmetric about the centre of their line -/

/-- Four points of the column `j` at the doubled distances `x` and `3x` from its centre, where
`x = 2k + 1 + n % 2`. -/
def p386_colB (n j k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2.val = j ∧
    (2 * p.1.val + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * p.1.val + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * p.1.val + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * p.1.val + 1 = n + 3 * (2 * k + 1 + n % 2))

theorem p386_mem_colB (n j k : ℕ) (p : Fin n × Fin n) : p ∈ p386_colB n j k ↔ p.2.val = j ∧
    (2 * p.1.val + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * p.1.val + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * p.1.val + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * p.1.val + 1 = n + 3 * (2 * k + 1 + n % 2)) := by
  unfold p386_colB
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_colB_elts (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    ∃ e1 e2 e3 e4 : Fin n × Fin n, p386_colB n j k = {e1, e2, e3, e4} ∧
      (e1.2.val = j ∧ e2.2.val = j ∧ e3.2.val = j ∧ e4.2.val = j) ∧
      2 * e1.1.val + 3 * (2 * k + 1 + n % 2) + 1 = n ∧ 2 * e2.1.val + (2 * k + 1 + n % 2) + 1 = n ∧
      2 * e3.1.val + 1 = n + (2 * k + 1 + n % 2) ∧ 2 * e4.1.val + 1 = n + 3 * (2 * k + 1 + n % 2) := by
  refine ⟨(⟨(n - 1 - 3 * (2 * k + 1 + n % 2)) / 2, by omega⟩, ⟨j, hj⟩),
    (⟨(n - 1 - (2 * k + 1 + n % 2)) / 2, by omega⟩, ⟨j, hj⟩),
    (⟨(n - 1 + (2 * k + 1 + n % 2)) / 2, by omega⟩, ⟨j, hj⟩),
    (⟨(n - 1 + 3 * (2 * k + 1 + n % 2)) / 2, by omega⟩, ⟨j, hj⟩),
    ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [p386_mem_colB]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega

theorem p386_colB_card (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    (p386_colB n j k).card = 4 := by
  obtain ⟨e1, e2, e3, e4, he, _, h1, h2, h3, h4⟩ := p386_colB_elts n j k hj hk
  have a1 : e1 ∉ ({e2, e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> omega
  have a2 : e2 ∉ ({e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have a3 : e3 ∉ ({e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_singleton]
    rintro rfl
    omega
  rw [he, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_insert_of_notMem a3, Finset.card_singleton]

theorem p386_colB_bad (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    ¬ OMA.S_oeis_a296999.Admissible (p386_colB n j k) := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, g3, _⟩, h1, h2, h3, h4⟩ := p386_colB_elts n j k hj hk
  intro hA
  have m1 : e1 ∈ p386_colB n j k := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_colB n j k := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_colB n j k := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hne : e1 ≠ e3 := by
    rintro rfl
    omega
  exact (hA e1 m1 e2 m2 e3 m3 hne).2 ⟨Fin.ext (by omega), Fin.ext (by omega), by omega⟩

theorem p386_colB_inj (n j k j' k' : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n)
    (h : p386_colB n j k = p386_colB n j' k') : j = j' ∧ k = k' := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, _, _⟩, h1, h2, h3, h4⟩ := p386_colB_elts n j k hj hk
  have m1 : e1 ∈ p386_colB n j' k' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_colB n j' k' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rw [p386_mem_colB] at m1 m2
  omega

/-- Four points of the row `j` at the doubled distances `x` and `3x` from its centre, where
`x = 2k + 1 + n % 2`. -/
def p386_rowB (n j k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val = j ∧
    (2 * p.2.val + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * p.2.val + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * p.2.val + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * p.2.val + 1 = n + 3 * (2 * k + 1 + n % 2))

theorem p386_mem_rowB (n j k : ℕ) (p : Fin n × Fin n) : p ∈ p386_rowB n j k ↔ p.1.val = j ∧
    (2 * p.2.val + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * p.2.val + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * p.2.val + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * p.2.val + 1 = n + 3 * (2 * k + 1 + n % 2)) := by
  unfold p386_rowB
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_rowB_elts (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    ∃ e1 e2 e3 e4 : Fin n × Fin n, p386_rowB n j k = {e1, e2, e3, e4} ∧
      (e1.1.val = j ∧ e2.1.val = j ∧ e3.1.val = j ∧ e4.1.val = j) ∧
      2 * e1.2.val + 3 * (2 * k + 1 + n % 2) + 1 = n ∧ 2 * e2.2.val + (2 * k + 1 + n % 2) + 1 = n ∧
      2 * e3.2.val + 1 = n + (2 * k + 1 + n % 2) ∧ 2 * e4.2.val + 1 = n + 3 * (2 * k + 1 + n % 2) := by
  refine ⟨(⟨j, hj⟩, ⟨(n - 1 - 3 * (2 * k + 1 + n % 2)) / 2, by omega⟩),
    (⟨j, hj⟩, ⟨(n - 1 - (2 * k + 1 + n % 2)) / 2, by omega⟩),
    (⟨j, hj⟩, ⟨(n - 1 + (2 * k + 1 + n % 2)) / 2, by omega⟩),
    (⟨j, hj⟩, ⟨(n - 1 + 3 * (2 * k + 1 + n % 2)) / 2, by omega⟩),
    ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [p386_mem_rowB]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega

theorem p386_rowB_card (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    (p386_rowB n j k).card = 4 := by
  obtain ⟨e1, e2, e3, e4, he, _, h1, h2, h3, h4⟩ := p386_rowB_elts n j k hj hk
  have a1 : e1 ∉ ({e2, e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> omega
  have a2 : e2 ∉ ({e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have a3 : e3 ∉ ({e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_singleton]
    rintro rfl
    omega
  rw [he, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_insert_of_notMem a3, Finset.card_singleton]

theorem p386_rowB_bad (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    ¬ OMA.S_oeis_a296999.Admissible (p386_rowB n j k) := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, g3, _⟩, h1, h2, h3, h4⟩ := p386_rowB_elts n j k hj hk
  intro hA
  have m1 : e1 ∈ p386_rowB n j k := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_rowB n j k := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_rowB n j k := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hne : e1 ≠ e3 := by
    rintro rfl
    omega
  exact (hA e1 m1 e2 m2 e3 m3 hne).1 ⟨Fin.ext (by omega), Fin.ext (by omega), by omega⟩

theorem p386_rowB_inj (n j k j' k' : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n)
    (h : p386_rowB n j k = p386_rowB n j' k') : j = j' ∧ k = k' := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, _, _⟩, h1, h2, h3, h4⟩ := p386_rowB_elts n j k hj hk
  have m1 : e1 ∈ p386_rowB n j' k' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_rowB n j' k' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rw [p386_mem_rowB] at m1 m2
  omega

theorem p386_colB_ne_rowB (n j k j' k' : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n)
    (hj' : 2 * j' + 1 = n) : p386_colB n j k ≠ p386_rowB n j' k' := by
  intro h
  obtain ⟨e1, e2, e3, e4, he, _, h1, h2, h3, h4⟩ := p386_colB_elts n j k hj hk
  have m1 : e1 ∈ p386_rowB n j' k' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  rw [p386_mem_rowB] at m1
  omega

/-! ### Arithmetic of two pairs of points (statements about natural numbers only) -/

theorem p386_ar_valid (n a b k : ℕ) :
    2 * a + 1 < n →
    2 * b + 1 < n →
    3 * b + 1 = n + a ∨ 3 * a + 1 = n + b →
    4 * k + a + b + 3 + 2 * (n % 2) = n →
    3 * (2 * k + 1 + n % 2) + 1 ≤ n := by
  intros
  omega

theorem p386_ar_k (n a b : ℕ) :
    2 * a + 1 < n →
    2 * b + 1 < n →
    3 * b + 1 = n + a ∨ 3 * a + 1 = n + b →
    4 * ((n - (a + b + 3 + 2 * (n % 2))) / 4) + a + b + 3 + 2 * (n % 2) = n := by
  intros
  omega

theorem p386_ar2_row1 (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n ∨ (2 * u1 + 1 = n ∧ 2 * u2 + 1 < n) →
    2 * v1 + 1 < n ∨ (2 * v1 + 1 = n ∧ 2 * v2 + 1 < n) →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 + u2 + 1 = n) ∨ (p1 + v1 + 1 = n ∧ p2 + v2 + 1 = n)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 + u2 + 1 = n) ∨ (q1 + v1 + 1 = n ∧ q2 + v2 + 1 = n)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 + u2 + 1 = n) ∨ (r1 + v1 + 1 = n ∧ r2 + v2 + 1 = n)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p1 = q1 →
    r1 = q1 →
    p2 + r2 = 2 * q2 →
    2 * u1 + 1 = n ∧ 2 * v1 + 1 = n := by
  intros
  omega

theorem p386_ar2_row2 (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n ∨ (2 * u1 + 1 = n ∧ 2 * u2 + 1 < n) →
    2 * v1 + 1 < n ∨ (2 * v1 + 1 = n ∧ 2 * v2 + 1 < n) →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 + u2 + 1 = n) ∨ (p1 + v1 + 1 = n ∧ p2 + v2 + 1 = n)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 + u2 + 1 = n) ∨ (q1 + v1 + 1 = n ∧ q2 + v2 + 1 = n)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 + u2 + 1 = n) ∨ (r1 + v1 + 1 = n ∧ r2 + v2 + 1 = n)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p1 = q1 →
    r1 = q1 →
    p2 + r2 = 2 * q2 →
    2 * u1 + 1 = n →
    2 * v1 + 1 = n →
    (3 * v2 + 1 = n + u2 ∨ 3 * u2 + 1 = n + v2) := by
  intros
  omega

theorem p386_ar2_col1 (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n ∨ (2 * u1 + 1 = n ∧ 2 * u2 + 1 < n) →
    2 * v1 + 1 < n ∨ (2 * v1 + 1 = n ∧ 2 * v2 + 1 < n) →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 + u2 + 1 = n) ∨ (p1 + v1 + 1 = n ∧ p2 + v2 + 1 = n)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 + u2 + 1 = n) ∨ (q1 + v1 + 1 = n ∧ q2 + v2 + 1 = n)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 + u2 + 1 = n) ∨ (r1 + v1 + 1 = n ∧ r2 + v2 + 1 = n)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p2 = q2 →
    r2 = q2 →
    p1 + r1 = 2 * q1 →
    2 * u2 + 1 = n ∧ 2 * v2 + 1 = n := by
  intros
  omega

theorem p386_ar2_col2 (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n ∨ (2 * u1 + 1 = n ∧ 2 * u2 + 1 < n) →
    2 * v1 + 1 < n ∨ (2 * v1 + 1 = n ∧ 2 * v2 + 1 < n) →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 + u2 + 1 = n) ∨ (p1 + v1 + 1 = n ∧ p2 + v2 + 1 = n)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 + u2 + 1 = n) ∨ (q1 + v1 + 1 = n ∧ q2 + v2 + 1 = n)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 + u2 + 1 = n) ∨ (r1 + v1 + 1 = n ∧ r2 + v2 + 1 = n)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p2 = q2 →
    r2 = q2 →
    p1 + r1 = 2 * q1 →
    2 * u2 + 1 = n →
    2 * v2 + 1 = n →
    (3 * v1 + 1 = n + u1 ∨ 3 * u1 + 1 = n + v1) := by
  intros
  omega

theorem p386_ar2_rowset (n u1 u2 v1 v2 z1 z2 k : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    z1 < n →
    z2 < n →
    2 * u1 + 1 < n ∨ (2 * u1 + 1 = n ∧ 2 * u2 + 1 < n) →
    2 * v1 + 1 < n ∨ (2 * v1 + 1 = n ∧ 2 * v2 + 1 < n) →
    ¬ (u1 = v1 ∧ u2 = v2) →
    2 * u1 + 1 = n →
    2 * v1 + 1 = n →
    3 * v2 + 1 = n + u2 ∨ 3 * u2 + 1 = n + v2 →
    4 * k + u2 + v2 + 3 + 2 * (n % 2) = n →
    (((z1 = u1 ∧ z2 = u2) ∨ (z1 = v1 ∧ z2 = v2) ∨
      (z1 + u1 + 1 = n ∧ z2 + u2 + 1 = n) ∨ (z1 + v1 + 1 = n ∧ z2 + v2 + 1 = n)) ↔
    z1 = u1 ∧ (2 * z2 + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * z2 + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * z2 + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * z2 + 1 = n + 3 * (2 * k + 1 + n % 2))) := by
  intros
  omega

theorem p386_ar2_colset (n u1 u2 v1 v2 z1 z2 k : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    z1 < n →
    z2 < n →
    2 * u1 + 1 < n ∨ (2 * u1 + 1 = n ∧ 2 * u2 + 1 < n) →
    2 * v1 + 1 < n ∨ (2 * v1 + 1 = n ∧ 2 * v2 + 1 < n) →
    ¬ (u1 = v1 ∧ u2 = v2) →
    2 * u2 + 1 = n →
    2 * v2 + 1 = n →
    3 * v1 + 1 = n + u1 ∨ 3 * u1 + 1 = n + v1 →
    4 * k + u1 + v1 + 3 + 2 * (n % 2) = n →
    (((z1 = u1 ∧ z2 = u2) ∨ (z1 = v1 ∧ z2 = v2) ∨
      (z1 + u1 + 1 = n ∧ z2 + u2 + 1 = n) ∨ (z1 + v1 + 1 = n ∧ z2 + v2 + 1 = n)) ↔
    z2 = u2 ∧ (2 * z1 + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * z1 + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * z1 + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * z1 + 1 = n + 3 * (2 * k + 1 + n % 2))) := by
  intros
  omega

theorem p386_ar5_row (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n →
    2 * v1 + 1 < n →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 = u2) ∨ (p1 + v1 + 1 = n ∧ p2 = v2)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 = u2) ∨ (q1 + v1 + 1 = n ∧ q2 = v2)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 = u2) ∨ (r1 + v1 + 1 = n ∧ r2 = v2)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p1 = q1 →
    r1 = q1 →
    p2 + r2 = 2 * q2 →
    False := by
  intros
  omega

theorem p386_ar5_col1 (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n →
    2 * v1 + 1 < n →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 = u2) ∨ (p1 + v1 + 1 = n ∧ p2 = v2)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 = u2) ∨ (q1 + v1 + 1 = n ∧ q2 = v2)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 = u2) ∨ (r1 + v1 + 1 = n ∧ r2 = v2)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p2 = q2 →
    r2 = q2 →
    p1 + r1 = 2 * q1 →
    u2 = v2 := by
  intros
  omega

theorem p386_ar5_col2 (n u1 u2 v1 v2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    2 * u1 + 1 < n →
    2 * v1 + 1 < n →
    ¬ (u1 = v1 ∧ u2 = v2) →
    ((p1 = u1 ∧ p2 = u2) ∨ (p1 = v1 ∧ p2 = v2) ∨
      (p1 + u1 + 1 = n ∧ p2 = u2) ∨ (p1 + v1 + 1 = n ∧ p2 = v2)) →
    ((q1 = u1 ∧ q2 = u2) ∨ (q1 = v1 ∧ q2 = v2) ∨
      (q1 + u1 + 1 = n ∧ q2 = u2) ∨ (q1 + v1 + 1 = n ∧ q2 = v2)) →
    ((r1 = u1 ∧ r2 = u2) ∨ (r1 = v1 ∧ r2 = v2) ∨
      (r1 + u1 + 1 = n ∧ r2 = u2) ∨ (r1 + v1 + 1 = n ∧ r2 = v2)) →
    ¬ (p1 = r1 ∧ p2 = r2) →
    p2 = q2 →
    r2 = q2 →
    p1 + r1 = 2 * q1 →
    u2 = v2 →
    (3 * v1 + 1 = n + u1 ∨ 3 * u1 + 1 = n + v1) := by
  intros
  omega

theorem p386_ar5_colset (n u1 u2 v1 v2 z1 z2 k : ℕ) :
    u1 < n →
    u2 < n →
    v1 < n →
    v2 < n →
    z1 < n →
    z2 < n →
    2 * u1 + 1 < n →
    2 * v1 + 1 < n →
    ¬ (u1 = v1 ∧ u2 = v2) →
    u2 = v2 →
    3 * v1 + 1 = n + u1 ∨ 3 * u1 + 1 = n + v1 →
    4 * k + u1 + v1 + 3 + 2 * (n % 2) = n →
    (((z1 = u1 ∧ z2 = u2) ∨ (z1 = v1 ∧ z2 = v2) ∨
      (z1 + u1 + 1 = n ∧ z2 = u2) ∨ (z1 + v1 + 1 = n ∧ z2 = v2)) ↔
    z2 = u2 ∧ (2 * z1 + (2 * k + 1 + n % 2) + 1 = n ∨ 2 * z1 + 3 * (2 * k + 1 + n % 2) + 1 = n ∨
      2 * z1 + 1 = n + (2 * k + 1 + n % 2) ∨ 2 * z1 + 1 = n + 3 * (2 * k + 1 + n % 2))) := by
  intros
  omega

/-! ### C2: the half turn -/

/-- The centre of the grid (present for odd `n` only). -/
def p386_cen (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 = n

/-- One point of each pair exchanged by the half turn. -/
def p386_half (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 2 * p.1.val + 1 < n ∨ (2 * p.1.val + 1 = n ∧ 2 * p.2.val + 1 < n)

theorem p386_ht_data (n : ℕ) : p386_InvData (p386_act n 2) (p386_cen n) (p386_half n) := by
  rw [p386_act_2]
  unfold p386_InvData p386_cen p386_half
  refine ⟨fun p => ?_, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [Fin.rev_rev]
  · have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
    omega
  · have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Prod.ext (Fin.ext (by simp only [Fin.val_rev]; omega))
      (Fin.ext (by simp only [Fin.val_rev]; omega))
  · have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hp ⊢
    omega
  · have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega

theorem p386_half_card (n : ℕ) : (p386_half n).card = n * n / 2 := by
  have h1 := p386_dom_card _ _ _ (p386_ht_data n)
  have h2 : (p386_cen n).card = n % 2 := p386_centre_card n
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  omega

/-- A non-admissible 4-set invariant under the half turn is one of the sets `colB`, `rowB` on the
middle column or row. -/
theorem p386_ht_bad (n : ℕ) (S : Finset (Fin n × Fin n))
    (hS : S ∈ p386_J (p386_act n 2) (p386_cen n) (p386_half n) 0 2)
    (hb : ¬ OMA.S_oeis_a296999.Admissible S) :
    ∃ j k : ℕ, 2 * j + 1 = n ∧ 3 * (2 * k + 1 + n % 2) + 1 ≤ n ∧
      (S = p386_colB n j k ∨ S = p386_rowB n j k) := by
  obtain ⟨u, v, hu, hv, huv, hmem⟩ := p386_two _ _ _ (p386_ht_data n) S hS
  have huv' : ¬ (u.1.val = v.1.val ∧ u.2.val = v.2.val) :=
    fun h => huv (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  unfold p386_half at hu hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have b1 := u.1.isLt
  have b2 := u.2.isLt
  have b3 := v.1.isLt
  have b4 := v.2.isLt
  have hmem' : ∀ z : Fin n × Fin n, z ∈ S ↔
      ((z.1.val = u.1.val ∧ z.2.val = u.2.val) ∨ (z.1.val = v.1.val ∧ z.2.val = v.2.val) ∨
        (z.1.val + u.1.val + 1 = n ∧ z.2.val + u.2.val + 1 = n) ∨
        (z.1.val + v.1.val + 1 = n ∧ z.2.val + v.2.val + 1 = n)) := by
    intro z
    rw [hmem z, p386_act_2]
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  obtain ⟨p, hp, q, hq, r, hr, hne, hbad⟩ := p386_not_adm n S hb
  have hne' : ¬ (p.1.val = r.1.val ∧ p.2.val = r.2.val) :=
    fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rw [hmem'] at hp hq hr
  simp only [Fin.ext_iff] at hbad
  rcases hbad with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · have k1 := p386_ar2_row1 n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3
    have k2 := p386_ar2_row2 n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3
      k1.1 k1.2
    clear hp hq hr
    have hu2 : 2 * u.2.val + 1 < n := by omega
    have hv2 : 2 * v.2.val + 1 < n := by omega
    have hk := p386_ar_k n _ _ hu2 hv2 k2
    refine ⟨u.1.val, (n - (u.2.val + v.2.val + 3 + 2 * (n % 2))) / 4, k1.1,
      p386_ar_valid n _ _ _ hu2 hv2 k2 hk, Or.inr ?_⟩
    ext z
    rw [hmem' z, p386_mem_rowB]
    exact p386_ar2_rowset n _ _ _ _ _ _ _ b1 b2 b3 b4 z.1.isLt z.2.isLt hu hv huv' k1.1 k1.2 k2 hk
  · have k1 := p386_ar2_col1 n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3
    have k2 := p386_ar2_col2 n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3
      k1.1 k1.2
    clear hp hq hr
    have hu2 : 2 * u.1.val + 1 < n := by omega
    have hv2 : 2 * v.1.val + 1 < n := by omega
    have hk := p386_ar_k n _ _ hu2 hv2 k2
    refine ⟨u.2.val, (n - (u.1.val + v.1.val + 3 + 2 * (n % 2))) / 4, k1.1,
      p386_ar_valid n _ _ _ hu2 hv2 k2 hk, Or.inl ?_⟩
    ext z
    rw [hmem' z, p386_mem_colB]
    exact p386_ar2_colset n _ _ _ _ _ _ _ b1 b2 b3 b4 z.1.isLt z.2.isLt hu hv huv' k1.1 k1.2 k2 hk

theorem p386_colB_ht_mem (n j k : ℕ) (hj : 2 * j + 1 = n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    p386_colB n j k ∈ p386_J (p386_act n 2) (p386_cen n) (p386_half n) 0 2 := by
  refine p386_J02_of _ _ _ (p386_ht_data n) _ (p386_colB_card n j k (by omega) hk) ?_ ?_
  · refine p386_inv_of_step _ (p386_ht_data n).1 _ (fun p hp => ?_)
    have b1 := p.1.isLt
    have b2 := p.2.isLt
    rw [p386_mem_colB] at hp ⊢
    rw [p386_act_2]
    simp only [Fin.val_rev]
    omega
  · intro p hp hF
    unfold p386_cen at hF
    rw [p386_mem_colB] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    omega

theorem p386_rowB_ht_mem (n j k : ℕ) (hj : 2 * j + 1 = n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    p386_rowB n j k ∈ p386_J (p386_act n 2) (p386_cen n) (p386_half n) 0 2 := by
  refine p386_J02_of _ _ _ (p386_ht_data n) _ (p386_rowB_card n j k (by omega) hk) ?_ ?_
  · refine p386_inv_of_step _ (p386_ht_data n).1 _ (fun p hp => ?_)
    have b1 := p.1.isLt
    have b2 := p.2.isLt
    rw [p386_mem_rowB] at hp ⊢
    rw [p386_act_2]
    simp only [Fin.val_rev]
    omega
  · intro p hp hF
    unfold p386_cen at hF
    rw [p386_mem_rowB] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    omega

/-- The number of non-admissible 4-sets invariant under the half turn. -/
theorem p386_ht_bad_card (n : ℕ) :
    ((p386_J (p386_act n 2) (p386_cen n) (p386_half n) 0 2).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card = 2 * (n % 2) * ((n - 1) / 2 / 3) := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [h0, mul_zero, zero_mul, Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr (fun S hS hb => ?_)
    obtain ⟨j, k, hj, _, _⟩ := p386_ht_bad n S hS hb
    omega
  · have e : ((p386_J (p386_act n 2) (p386_cen n) (p386_half n) 0 2).filter
        fun S => ¬ OMA.S_oeis_a296999.Admissible S) =
        (Finset.range ((n - 1) / 2 / 3)).image (fun k => p386_colB n (n / 2) k) ∪
          (Finset.range ((n - 1) / 2 / 3)).image (fun k => p386_rowB n (n / 2) k) := by
      ext S
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨hS, hb⟩
        obtain ⟨j, k, hj, hk, hS'⟩ := p386_ht_bad n S hS hb
        have hj' : j = n / 2 := by omega
        rw [hj'] at hS'
        rcases hS' with hS' | hS'
        · exact Or.inl ⟨k, Finset.mem_range.mpr (by omega), hS'.symm⟩
        · exact Or.inr ⟨k, Finset.mem_range.mpr (by omega), hS'.symm⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · rw [Finset.mem_range] at hk
          exact ⟨p386_colB_ht_mem n (n / 2) k (by omega) (by omega),
            p386_colB_bad n (n / 2) k (by omega) (by omega)⟩
        · rw [Finset.mem_range] at hk
          exact ⟨p386_rowB_ht_mem n (n / 2) k (by omega) (by omega),
            p386_rowB_bad n (n / 2) k (by omega) (by omega)⟩
    have i1 : Set.InjOn (fun k => p386_colB n (n / 2) k)
        ((Finset.range ((n - 1) / 2 / 3) : Finset ℕ) : Set ℕ) := by
      intro a ha b _ hab
      rw [Finset.mem_coe, Finset.mem_range] at ha
      exact (p386_colB_inj n (n / 2) a (n / 2) b (by omega) (by omega) hab).2
    have i2 : Set.InjOn (fun k => p386_rowB n (n / 2) k)
        ((Finset.range ((n - 1) / 2 / 3) : Finset ℕ) : Set ℕ) := by
      intro a ha b _ hab
      rw [Finset.mem_coe, Finset.mem_range] at ha
      exact (p386_rowB_inj n (n / 2) a (n / 2) b (by omega) (by omega) hab).2
    have d : Disjoint ((Finset.range ((n - 1) / 2 / 3)).image (fun k => p386_colB n (n / 2) k))
        ((Finset.range ((n - 1) / 2 / 3)).image (fun k => p386_rowB n (n / 2) k)) := by
      rw [Finset.disjoint_left]
      intro S h1' h2'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp h2'
      rw [Finset.mem_range] at hk
      exact p386_colB_ne_rowB n (n / 2) k (n / 2) k' (by omega) (by omega) (by omega) hk'.symm
    rw [e, Finset.card_union_of_disjoint d, Finset.card_image_of_injOn i1,
      Finset.card_image_of_injOn i2, Finset.card_range, h1]
    omega

/-- (C2) The half turn. -/
theorem p386_C2 (n : ℕ) :
    p386_fix n 2 + 2 * (n % 2) * ((n - 1) / 2 / 3) = (n * n / 2).choose 2 := by
  have h := p386_split n 2 _ _ (p386_ht_data n)
  have hf : (p386_cen n).card = n % 2 := p386_centre_card n
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [p386_bad_zero _ _ _ (p386_ht_data n) 4 0 (by omega),
    p386_bad_zero _ _ _ (p386_ht_data n) 2 1 (by omega), p386_ht_bad_card, hf, p386_half_card,
    Nat.choose_eq_zero_of_lt (by omega : n % 2 < 4), Nat.choose_eq_zero_of_lt hlt] at h
  omega

/-! ### C5: the reflection in the horizontal axis, `(i, j) ↦ (n - 1 - i, j)` -/

/-- The middle row (present for odd `n` only). -/
def p386_mid (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => 2 * p.1.val + 1 = n

/-- The rows below the middle. -/
def p386_low (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => 2 * p.1.val + 1 < n

theorem p386_ax_data (n : ℕ) : p386_InvData (p386_act n 5) (p386_mid n) (p386_low n) := by
  rw [p386_act_5]
  unfold p386_InvData p386_mid p386_low
  refine ⟨fun p => ?_, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [Fin.rev_rev]
  · have h1 := p.1.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
    omega
  · have h1 := p.1.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Prod.ext (Fin.ext (by simp only [Fin.val_rev]; omega)) rfl
  · have h1 := p.1.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hp ⊢
    omega
  · have h1 := p.1.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    omega

/-- A non-admissible 4-set made of two pairs exchanged by the reflection is a set `colB`. -/
theorem p386_ax_bad (n : ℕ) (S : Finset (Fin n × Fin n))
    (hS : S ∈ p386_J (p386_act n 5) (p386_mid n) (p386_low n) 0 2)
    (hb : ¬ OMA.S_oeis_a296999.Admissible S) :
    ∃ j k : ℕ, j < n ∧ 3 * (2 * k + 1 + n % 2) + 1 ≤ n ∧ S = p386_colB n j k := by
  obtain ⟨u, v, hu, hv, huv, hmem⟩ := p386_two _ _ _ (p386_ax_data n) S hS
  have huv' : ¬ (u.1.val = v.1.val ∧ u.2.val = v.2.val) :=
    fun h => huv (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  unfold p386_low at hu hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have b1 := u.1.isLt
  have b2 := u.2.isLt
  have b3 := v.1.isLt
  have b4 := v.2.isLt
  have hmem' : ∀ z : Fin n × Fin n, z ∈ S ↔
      ((z.1.val = u.1.val ∧ z.2.val = u.2.val) ∨ (z.1.val = v.1.val ∧ z.2.val = v.2.val) ∨
        (z.1.val + u.1.val + 1 = n ∧ z.2.val = u.2.val) ∨
        (z.1.val + v.1.val + 1 = n ∧ z.2.val = v.2.val)) := by
    intro z
    rw [hmem z, p386_act_5]
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  obtain ⟨p, hp, q, hq, r, hr, hne, hbad⟩ := p386_not_adm n S hb
  have hne' : ¬ (p.1.val = r.1.val ∧ p.2.val = r.2.val) :=
    fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rw [hmem'] at hp hq hr
  simp only [Fin.ext_iff] at hbad
  rcases hbad with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · exact (p386_ar5_row n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3).elim
  · have k1 := p386_ar5_col1 n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3
    have k2 := p386_ar5_col2 n _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hu hv huv' hp hq hr hne' c1 c2 c3
      k1
    clear hp hq hr
    have hk := p386_ar_k n _ _ hu hv k2
    refine ⟨u.2.val, (n - (u.1.val + v.1.val + 3 + 2 * (n % 2))) / 4, b2,
      p386_ar_valid n _ _ _ hu hv k2 hk, ?_⟩
    ext z
    rw [hmem' z, p386_mem_colB]
    exact p386_ar5_colset n _ _ _ _ _ _ _ b1 b2 b3 b4 z.1.isLt z.2.isLt hu hv huv' k1 k2 hk

theorem p386_colB_ax_mem (n j k : ℕ) (hj : j < n) (hk : 3 * (2 * k + 1 + n % 2) + 1 ≤ n) :
    p386_colB n j k ∈ p386_J (p386_act n 5) (p386_mid n) (p386_low n) 0 2 := by
  refine p386_J02_of _ _ _ (p386_ax_data n) _ (p386_colB_card n j k hj hk) ?_ ?_
  · refine p386_inv_of_step _ (p386_ax_data n).1 _ (fun p hp => ?_)
    have b1 := p.1.isLt
    rw [p386_mem_colB] at hp ⊢
    rw [p386_act_5]
    simp only [Fin.val_rev]
    omega
  · intro p hp hF
    unfold p386_mid at hF
    rw [p386_mem_colB] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    omega

/-- The number of non-admissible 4-sets made of two pairs exchanged by the reflection. -/
theorem p386_ax_bad_card (n : ℕ) :
    ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 0 2).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card = n * ((n + 2 - 3 * (n % 2)) / 6) := by
  have e : ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 0 2).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S) =
      (Finset.range n ×ˢ Finset.range ((n + 2 - 3 * (n % 2)) / 6)).image
        (fun x : ℕ × ℕ => p386_colB n x.1 x.2) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hS, hb⟩
      obtain ⟨j, k, hj, hk, hS'⟩ := p386_ax_bad n S hS hb
      exact ⟨(j, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
        Finset.mem_range.mpr (by omega)⟩, hS'.symm⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      exact ⟨p386_colB_ax_mem n x.1 x.2 hx.1 (by omega),
        p386_colB_bad n x.1 x.2 hx.1 (by omega)⟩
  have i1 : Set.InjOn (fun x : ℕ × ℕ => p386_colB n x.1 x.2)
      ((Finset.range n ×ˢ Finset.range ((n + 2 - 3 * (n % 2)) / 6) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
    intro a ha b _ hab
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha
    have h1 := p386_colB_inj n a.1 a.2 b.1 b.2 ha.1 (by omega) hab
    exact Prod.ext h1.1 h1.2
  rw [e, Finset.card_image_of_injOn i1, Finset.card_product, Finset.card_range, Finset.card_range]

theorem p386_mid_card_even (n : ℕ) (h : n % 2 = 0) : (p386_mid n).card = 0 := by
  unfold p386_mid
  rw [Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr (fun p _ hp => by omega)

/-- (C5, even `n`) The reflection in an axis between two rows. -/
theorem p386_C5_even (n : ℕ) (h0 : n % 2 = 0) :
    p386_fix n 5 + n * ((n + 2) / 6) = (n * n / 2).choose 2 := by
  have h := p386_split n 5 _ _ (p386_ax_data n)
  have hf := p386_mid_card_even n h0
  have ha := p386_dom_card _ _ _ (p386_ax_data n)
  rw [Fintype.card_prod, Fintype.card_fin, hf] at ha
  have ha' : (p386_low n).card = n * n / 2 := by omega
  rw [p386_bad_zero _ _ _ (p386_ax_data n) 4 0 (by omega),
    p386_bad_zero _ _ _ (p386_ax_data n) 2 1 (by omega), p386_ax_bad_card, hf, ha', h0] at h
  simp only [Nat.choose_zero_succ, zero_mul, zero_add, mul_zero, Nat.sub_zero] at h
  exact h

/-! ### C5 for odd `n`: two points of the middle row and one pair exchanged by the reflection -/

theorem p386_mid_card_odd (n : ℕ) (ho : n % 2 = 1) : (p386_mid n).card = n := by
  have h : (p386_mid n).card = (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun p _ => p.2) (fun p _ => Finset.mem_univ _) ?_ ?_
    · intro p hp q hq hpq
      unfold p386_mid at hp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext (Fin.ext (by omega)) hpq
    · intro j _
      refine ⟨(⟨n / 2, by omega⟩, j), ?_, rfl⟩
      unfold p386_mid
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [h, Finset.card_univ, Fintype.card_fin]

theorem p386_low_card_odd (n : ℕ) (ho : n % 2 = 1) : (p386_low n).card = n.choose 2 := by
  have h1 := p386_dom_card _ _ _ (p386_ax_data n)
  rw [Fintype.card_prod, Fintype.card_fin, p386_mid_card_odd n ho] at h1
  have h2 : n * (n - 1) + n = n * n := by
    rcases n with _ | k
    · rfl
    · rw [Nat.add_sub_cancel]
      ring
  rw [Nat.choose_two_right]
  omega

/-- The point of the middle row in the column of `u`. -/
def p386_cpt (n : ℕ) (u : Fin n × Fin n) : Fin n × Fin n :=
  (⟨n / 2, Nat.div_lt_self (lt_of_le_of_lt (Nat.zero_le _) u.1.isLt) (by norm_num)⟩, u.2)

theorem p386_cpt_mem (n : ℕ) (ho : n % 2 = 1) (u : Fin n × Fin n) : p386_cpt n u ∈ p386_mid n := by
  unfold p386_mid p386_cpt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The pairs (a point `u` below the middle row, a point of the middle row outside the column of
`u`). -/
def p386_W (n : ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (p386_low n ×ˢ p386_mid n).filter fun x => ¬ (x.2.2 = x.1.2)

/-- The placement made of `u`, its mirror image, the point of the middle row between them and one
more point of the middle row. -/
def p386_Gm (n : ℕ) (x : (Fin n × Fin n) × (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  p386_Phi (p386_act n 5) {p386_cpt n x.1, x.2} {x.1}

theorem p386_W_card (n : ℕ) (ho : n % 2 = 1) : (p386_W n).card = n.choose 2 * (n - 1) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := p386_low n ×ˢ p386_mid n)
    (fun x : (Fin n × Fin n) × (Fin n × Fin n) => x.2.2 = x.1.2)
  have h2 : ((p386_low n ×ˢ p386_mid n).filter fun x => x.2.2 = x.1.2).card =
      (p386_low n).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    · intro x hx y hy hxy
      have hxy' : x.1 = y.1 := hxy
      rw [Finset.mem_filter, Finset.mem_product] at hx hy
      have m1 := hx.1.2
      have m2 := hy.1.2
      unfold p386_mid at m1 m2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      have e2 : x.2.2 = y.2.2 := by rw [hx.2, hy.2, hxy']
      exact Prod.ext hxy' (Prod.ext (Fin.ext (by omega)) e2)
    · intro u hu
      refine ⟨(u, p386_cpt n u), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hu, p386_cpt_mem n ho u⟩, rfl⟩
  rw [h2, Finset.card_product, p386_mid_card_odd n ho, p386_low_card_odd n ho] at h1
  have h3 : n.choose 2 * n = n.choose 2 * (n - 1) + n.choose 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
  unfold p386_W
  omega

theorem p386_W_D (n : ℕ) (ho : n % 2 = 1) (x : (Fin n × Fin n) × (Fin n × Fin n))
    (hx : x ∈ p386_W n) : ({p386_cpt n x.1, x.2} : Finset (Fin n × Fin n)) ⊆ p386_mid n := by
  unfold p386_W at hx
  rw [Finset.mem_filter, Finset.mem_product] at hx
  intro z hz
  rcases Finset.mem_insert.mp hz with h | h
  · rw [h]
    exact p386_cpt_mem n ho x.1
  · rw [Finset.mem_singleton.mp h]
    exact hx.1.2

theorem p386_W_U (n : ℕ) (x : (Fin n × Fin n) × (Fin n × Fin n)) (hx : x ∈ p386_W n) :
    ({x.1} : Finset (Fin n × Fin n)) ⊆ p386_low n := by
  unfold p386_W at hx
  rw [Finset.mem_filter, Finset.mem_product] at hx
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  exact hx.1.1

theorem p386_Gm_mem (n : ℕ) (ho : n % 2 = 1) (x : (Fin n × Fin n) × (Fin n × Fin n))
    (hx : x ∈ p386_W n) : p386_Gm n x ∈ (p386_J (p386_act n 5) (p386_mid n) (p386_low n) 2 1).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S := by
  have hD := p386_W_D n ho x hx
  have hU := p386_W_U n x hx
  have hne : p386_cpt n x.1 ≠ x.2 := by
    unfold p386_W at hx
    rw [Finset.mem_filter] at hx
    intro h
    exact hx.2 (by rw [← h]; rfl)
  rw [Finset.mem_filter, p386_mem_J]
  unfold p386_Gm
  refine ⟨⟨p386_inv_of_step _ (p386_ax_data n).1 _ (p386_Phi_step _ _ _ _ _ (p386_ax_data n) hD),
    ?_, ?_⟩, ?_⟩
  · rw [p386_Phi_inter_F _ _ _ _ _ (p386_ax_data n) hD hU]
    exact Finset.card_pair hne
  · rw [p386_Phi_inter_A _ _ _ _ _ (p386_ax_data n) hD hU]
    exact Finset.card_singleton _
  · intro hA
    have m1 : x.1 ∈ p386_Phi (p386_act n 5) {p386_cpt n x.1, x.2} {x.1} :=
      (p386_mem_Phi _ _ _ _).mpr (Or.inr (Or.inl (Finset.mem_singleton_self _)))
    have m2 : p386_cpt n x.1 ∈ p386_Phi (p386_act n 5) {p386_cpt n x.1, x.2} {x.1} :=
      (p386_mem_Phi _ _ _ _).mpr (Or.inl (Finset.mem_insert_self _ _))
    have m3 : p386_act n 5 x.1 ∈ p386_Phi (p386_act n 5) {p386_cpt n x.1, x.2} {x.1} :=
      (p386_mem_Phi _ _ _ _).mpr (Or.inr (Or.inr ⟨x.1, Finset.mem_singleton_self _, rfl⟩))
    have b1 := x.1.1.isLt
    have hlow := hU (Finset.mem_singleton_self _)
    unfold p386_low at hlow
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlow
    have e1 : (p386_act n 5 x.1).1.val = n - (x.1.1.val + 1) := by
      rw [p386_act_5]
      simp only [Fin.val_rev]
    have hne2 : x.1 ≠ p386_act n 5 x.1 := by
      intro h
      have h1 : x.1.1.val = (p386_act n 5 x.1).1.val := congrArg (fun z : Fin n × Fin n => z.1.val) h
      omega
    have e2 : (p386_cpt n x.1).1.val = n / 2 := rfl
    exact (hA x.1 m1 (p386_cpt n x.1) m2 (p386_act n 5 x.1) m3 hne2).2 ⟨rfl, rfl, by omega⟩

theorem p386_Gm_inj (n : ℕ) (ho : n % 2 = 1) (x : (Fin n × Fin n) × (Fin n × Fin n))
    (hx : x ∈ p386_W n) (y : (Fin n × Fin n) × (Fin n × Fin n)) (hy : y ∈ p386_W n)
    (h : p386_Gm n x = p386_Gm n y) : x = y := by
  unfold p386_Gm at h
  have hA : _ ∩ p386_low n = _ ∩ p386_low n := congrArg (fun S => S ∩ p386_low n) h
  have hF : _ ∩ p386_mid n = _ ∩ p386_mid n := congrArg (fun S => S ∩ p386_mid n) h
  rw [p386_Phi_inter_A _ _ _ _ _ (p386_ax_data n) (p386_W_D n ho x hx) (p386_W_U n x hx),
    p386_Phi_inter_A _ _ _ _ _ (p386_ax_data n) (p386_W_D n ho y hy) (p386_W_U n y hy)] at hA
  rw [p386_Phi_inter_F _ _ _ _ _ (p386_ax_data n) (p386_W_D n ho x hx) (p386_W_U n x hx),
    p386_Phi_inter_F _ _ _ _ _ (p386_ax_data n) (p386_W_D n ho y hy) (p386_W_U n y hy)] at hF
  have e1 : x.1 = y.1 := Finset.singleton_inj.mp hA
  have m : x.2 ∈ ({p386_cpt n y.1, y.2} : Finset (Fin n × Fin n)) := by
    rw [← hF]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  unfold p386_W at hx
  rw [Finset.mem_filter] at hx
  rcases Finset.mem_insert.mp m with h1 | h1
  · exfalso
    apply hx.2
    rw [h1, e1]
    rfl
  · exact Prod.ext e1 (Finset.mem_singleton.mp h1)

theorem p386_ar21_row (n d1a d1b d2a d2b u1 u2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n → 2 * d1a + 1 = n → 2 * d2a + 1 = n → ¬ (d1b = d2b) → 2 * u1 + 1 < n →
    ((p1 = d1a ∧ p2 = d1b) ∨ (p1 = d2a ∧ p2 = d2b) ∨ (p1 = u1 ∧ p2 = u2) ∨
      (p1 + u1 + 1 = n ∧ p2 = u2)) →
    ((q1 = d1a ∧ q2 = d1b) ∨ (q1 = d2a ∧ q2 = d2b) ∨ (q1 = u1 ∧ q2 = u2) ∨
      (q1 + u1 + 1 = n ∧ q2 = u2)) →
    ((r1 = d1a ∧ r2 = d1b) ∨ (r1 = d2a ∧ r2 = d2b) ∨ (r1 = u1 ∧ r2 = u2) ∨
      (r1 + u1 + 1 = n ∧ r2 = u2)) →
    ¬ (p1 = r1 ∧ p2 = r2) → p1 = q1 → r1 = q1 → p2 + r2 = 2 * q2 → False := by
  intros
  omega

theorem p386_ar21_col (n d1a d1b d2a d2b u1 u2 p1 p2 q1 q2 r1 r2 : ℕ) :
    u1 < n → 2 * d1a + 1 = n → 2 * d2a + 1 = n → ¬ (d1b = d2b) → 2 * u1 + 1 < n →
    ((p1 = d1a ∧ p2 = d1b) ∨ (p1 = d2a ∧ p2 = d2b) ∨ (p1 = u1 ∧ p2 = u2) ∨
      (p1 + u1 + 1 = n ∧ p2 = u2)) →
    ((q1 = d1a ∧ q2 = d1b) ∨ (q1 = d2a ∧ q2 = d2b) ∨ (q1 = u1 ∧ q2 = u2) ∨
      (q1 + u1 + 1 = n ∧ q2 = u2)) →
    ((r1 = d1a ∧ r2 = d1b) ∨ (r1 = d2a ∧ r2 = d2b) ∨ (r1 = u1 ∧ r2 = u2) ∨
      (r1 + u1 + 1 = n ∧ r2 = u2)) →
    ¬ (p1 = r1 ∧ p2 = r2) → p2 = q2 → r2 = q2 → p1 + r1 = 2 * q1 → d1b = u2 ∨ d2b = u2 := by
  intros
  omega

theorem p386_Gm_surj (n : ℕ) (ho : n % 2 = 1) (S : Finset (Fin n × Fin n))
    (hS : S ∈ (p386_J (p386_act n 5) (p386_mid n) (p386_low n) 2 1).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S) : ∃ x, ∃ (_ : x ∈ p386_W n), p386_Gm n x = S := by
  rw [Finset.mem_filter, p386_mem_J] at hS
  obtain ⟨⟨hinv, hF2, hA1⟩, hb⟩ := hS
  obtain ⟨d1, d2, hd, hD⟩ := Finset.card_eq_two.mp hF2
  obtain ⟨u, hU⟩ := Finset.card_eq_one.mp hA1
  have hPhi := p386_Phi_inter _ _ _ (p386_ax_data n) S hinv
  rw [hD, hU] at hPhi
  have md1 : d1 ∈ p386_mid n := by
    have h1 : d1 ∈ S ∩ p386_mid n := by
      rw [hD]
      exact Finset.mem_insert_self _ _
    exact (Finset.mem_inter.mp h1).2
  have md2 : d2 ∈ p386_mid n := by
    have h1 : d2 ∈ S ∩ p386_mid n := by
      rw [hD]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_inter.mp h1).2
  have mu : u ∈ p386_low n := by
    have h1 : u ∈ S ∩ p386_low n := by
      rw [hU]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp h1).2
  have md1' := md1
  have md2' := md2
  have mu' := mu
  unfold p386_mid at md1' md2'
  unfold p386_low at mu'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at md1' md2' mu'
  have b1 := u.1.isLt
  have hd' : ¬ (d1.2.val = d2.2.val) := fun h => hd (Prod.ext (Fin.ext (by omega)) (Fin.ext h))
  have hmem : ∀ z : Fin n × Fin n, z ∈ S ↔
      ((z.1.val = d1.1.val ∧ z.2.val = d1.2.val) ∨ (z.1.val = d2.1.val ∧ z.2.val = d2.2.val) ∨
        (z.1.val = u.1.val ∧ z.2.val = u.2.val) ∨
        (z.1.val + u.1.val + 1 = n ∧ z.2.val = u.2.val)) := by
    intro z
    have h0 : z ∈ S ↔ (z = d1 ∨ z = d2 ∨ z = u ∨ z = p386_act n 5 u) := by
      rw [← hPhi, p386_mem_Phi, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro ((h1 | h1) | h1 | ⟨q, hq, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · rw [Finset.mem_singleton.mp hq]
          exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (h1 | h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨u, Finset.mem_singleton_self _, h1.symm⟩)
    rw [h0, p386_act_5]
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_rev]
    omega
  obtain ⟨p, hp, q, hq, r, hr, hne, hbad⟩ := p386_not_adm n S hb
  have hne' : ¬ (p.1.val = r.1.val ∧ p.2.val = r.2.val) :=
    fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rw [hmem] at hp hq hr
  simp only [Fin.ext_iff] at hbad
  have key : d1.2.val = u.2.val ∨ d2.2.val = u.2.val := by
    rcases hbad with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · exact (p386_ar21_row n _ _ _ _ _ _ _ _ _ _ _ _ b1 md1' md2' hd' mu' hp hq hr hne' c1 c2
        c3).elim
    · exact p386_ar21_col n _ _ _ _ _ _ _ _ _ _ _ _ b1 md1' md2' hd' mu' hp hq hr hne' c1 c2 c3
  clear hp hq hr
  rcases key with k | k
  · have ec : p386_cpt n u = d1 := Prod.ext (Fin.ext (by show n / 2 = d1.1.val; omega))
      (Fin.ext k.symm)
    refine ⟨(u, d2), ?_, ?_⟩
    · unfold p386_W
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨mu, md2⟩, fun h => hd' (k.trans (congrArg Fin.val h).symm)⟩
    · show p386_Phi (p386_act n 5) {p386_cpt n u, d2} {u} = S
      rw [ec]
      exact hPhi
  · have ec : p386_cpt n u = d2 := Prod.ext (Fin.ext (by show n / 2 = d2.1.val; omega))
      (Fin.ext k.symm)
    refine ⟨(u, d1), ?_, ?_⟩
    · unfold p386_W
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨mu, md1⟩, fun h => hd' ((congrArg Fin.val h).trans k.symm)⟩
    · show p386_Phi (p386_act n 5) {p386_cpt n u, d1} {u} = S
      rw [ec, Finset.pair_comm]
      exact hPhi

/-- The number of non-admissible invariant 4-sets with two points on the middle row. -/
theorem p386_ax_bad21 (n : ℕ) (ho : n % 2 = 1) :
    ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 2 1).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card = n.choose 2 * (n - 1) := by
  rw [← p386_W_card n ho]
  symm
  exact Finset.card_bij (fun x _ => p386_Gm n x) (fun x hx => p386_Gm_mem n ho x hx)
    (fun x hx y hy h => p386_Gm_inj n ho x hx y hy h) (fun S hS => p386_Gm_surj n ho S hS)

/-- (C5, odd `n`) The count for the reflection in the middle row, from the number `b40` of
non-admissible 4-subsets of the middle row: `b40 + P + 3 T = T n`. -/
theorem p386_C5_odd_of (n : ℕ) (ho : n % 2 = 1) (T P : ℕ)
    (hR : ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 4 0).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card + P + 3 * T = T * n) :
    p386_fix n 5 + n * ((n - 1) / 2 / 3) + T * n =
      (n.choose 2).choose 2 + n.choose 2 * (n - 1).choose 2 + n.choose 4 + P + 3 * T := by
  have h := p386_split n 5 _ _ (p386_ax_data n)
  have e : (n + 2 - 3 * (n % 2)) / 6 = (n - 1) / 2 / 3 := by omega
  rw [p386_ax_bad21 n ho, p386_ax_bad_card, e, p386_mid_card_odd n ho, p386_low_card_odd n ho] at h
  have hp : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := rfl
    rw [Nat.choose_one_right] at h1
    rw [Nat.add_sub_cancel, h1, add_comm]
  have hcc := congrArg (fun t => n.choose 2 * t) hp
  simp only [Nat.mul_add] at hcc
  linarith

/-! ### Double counting of 4-sets against the 3-sets obtained by removing one point -/

/-- The number of points of `S` whose removal leaves a set with property `Q`. -/
def p386_c {V : Type} [DecidableEq V] (Q : Finset V → Prop) [DecidablePred Q] (S : Finset V) : ℕ :=
  (S.filter fun x => Q (S.erase x)).card

theorem p386_dc_pairs {V : Type} [DecidableEq V] (Q : Finset V → Prop) [DecidablePred Q]
    (U : Finset V) :
    ((U.powersetCard 4 ×ˢ U).filter fun y => y.2 ∈ y.1 ∧ Q (y.1.erase y.2)).card =
      (((U.powersetCard 3).filter Q ×ˢ U).filter fun y => y.2 ∉ y.1).card := by
  refine Finset.card_bij' (fun y _ => (y.1.erase y.2, y.2)) (fun y _ => (insert y.2 y.1, y.2))
    ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hy
    obtain ⟨⟨⟨hsub, hcard⟩, hU⟩, hmem, hQ⟩ := hy
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨⟨(Finset.erase_subset _ _).trans hsub, ?_⟩, hQ⟩, hU⟩, Finset.notMem_erase _ _⟩
    show (y.1.erase y.2).card = 3
    have h1 := Finset.card_erase_of_mem hmem
    omega
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard] at hy
    obtain ⟨⟨⟨⟨hsub, hcard⟩, hQ⟩, hU⟩, hnot⟩ := hy
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.insert_subset hU hsub, ?_⟩, hU⟩, Finset.mem_insert_self _ _, ?_⟩
    · show (insert y.2 y.1).card = 4
      have h1 := Finset.card_insert_of_notMem hnot
      omega
    · show Q ((insert y.2 y.1).erase y.2)
      rw [Finset.erase_insert hnot]
      exact hQ
  · intro y hy
    rw [Finset.mem_filter] at hy
    show (insert y.2 (y.1.erase y.2), y.2) = y
    rw [Finset.insert_erase hy.2.1]
  · intro y hy
    rw [Finset.mem_filter] at hy
    show ((insert y.2 y.1).erase y.2, y.2) = y
    rw [Finset.erase_insert hy.2]

theorem p386_dc_left {V : Type} [DecidableEq V] (Q : Finset V → Prop) [DecidablePred Q]
    (U : Finset V) :
    ((U.powersetCard 4 ×ˢ U).filter fun y => y.2 ∈ y.1 ∧ Q (y.1.erase y.2)).card =
      ∑ S ∈ U.powersetCard 4, p386_c Q S := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [← Finset.card_filter]
  unfold p386_c
  refine congrArg Finset.card ?_
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  have hsub := (Finset.mem_powersetCard.mp hS).1
  exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩

theorem p386_dc_right {V : Type} [DecidableEq V] (Q : Finset V → Prop) [DecidablePred Q]
    (U : Finset V) :
    (((U.powersetCard 3).filter Q ×ˢ U).filter fun y => y.2 ∉ y.1).card =
      ((U.powersetCard 3).filter Q).card * (U.card - 3) := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_const_nat (fun t ht => ?_)
  rw [← Finset.card_filter]
  rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
  refine Eq.trans (congrArg Finset.card (?_ : _ = U \ t)) ?_
  · ext x
    exact ⟨fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩,
      fun h => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩⟩
  · rw [Finset.card_sdiff_of_subset ht.1.1, ht.1.2]

/-- If no 4-subset of `U` has more than two points whose removal leaves a `Q`-set, then the 4-sets
with at least one such point, plus those with two, number `#(Q-triples) * (#U - 3)`. -/
theorem p386_dc {V : Type} [DecidableEq V] (Q : Finset V → Prop) [DecidablePred Q] (U : Finset V)
    (h2 : ∀ S ∈ U.powersetCard 4, p386_c Q S ≤ 2) :
    ((U.powersetCard 4).filter fun S => 1 ≤ p386_c Q S).card +
      ((U.powersetCard 4).filter fun S => p386_c Q S = 2).card =
      ((U.powersetCard 3).filter Q).card * (U.card - 3) := by
  rw [← p386_dc_right, ← p386_dc_pairs, p386_dc_left, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have h := h2 S hS
  by_cases h1 : 1 ≤ p386_c Q S
  · by_cases h3 : p386_c Q S = 2
    · rw [if_pos h1, if_pos h3]
      omega
    · rw [if_pos h1, if_neg h3]
      omega
  · rw [if_neg h1, if_neg (by omega)]
    omega

theorem p386_adm_mono (n : ℕ) (S T : Finset (Fin n × Fin n)) (h : T ⊆ S)
    (hA : OMA.S_oeis_a296999.Admissible S) : OMA.S_oeis_a296999.Admissible T :=
  fun p hp q hq r hr hne => hA p (h hp) q (h hq) r (h hr) hne

/-- A 4-set is non-admissible iff removing one of its points leaves a non-admissible 3-set. -/
theorem p386_bad_iff (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4) :
    ¬ OMA.S_oeis_a296999.Admissible S ↔
      1 ≤ p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S := by
  unfold p386_c
  constructor
  · intro hb
    obtain ⟨p, hp, q, hq, r, hr, hne, hbad⟩ := p386_not_adm n S hb
    have hx : ∃ x ∈ S, x ∉ ({p, q, r} : Finset (Fin n × Fin n)) := by
      by_contra hcon
      have hsub : S ⊆ {p, q, r} := by
        intro x hx
        by_contra hnot
        exact hcon ⟨x, hx, hnot⟩
      have h1 := Finset.card_le_card hsub
      have h2 : ({p, q, r} : Finset (Fin n × Fin n)).card ≤ 3 := Finset.card_le_three
      omega
    obtain ⟨x, hxS, hx⟩ := hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, ?_⟩⟩
    intro hA
    have mp : p ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h => hx (Or.inl h.symm), hp⟩
    have mq : q ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h => hx (Or.inr (Or.inl h.symm)), hq⟩
    have mr : r ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h => hx (Or.inr (Or.inr h.symm)), hr⟩
    have h3 := hA p mp q mq r mr hne
    rcases hbad with h4 | h4
    · exact h3.1 h4
    · exact h3.2 h4
  · intro h1 hA
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
    exact (Finset.mem_filter.mp hx).2 (p386_adm_mono n S _ (Finset.erase_subset _ _) hA)

theorem p386_fix0_eq (n : ℕ) : p386_fix n 0 =
    (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter
      OMA.S_oeis_a296999.Admissible).card := by
  unfold p386_fix p386_X
  exact congrArg Finset.card (Finset.filter_true_of_mem (fun S _ => p386_img_one n S))

/-- (C0) from three facts about the grid: at most two removable points, the number `2 n T` of
non-admissible 3-sets and the number `2 n P` of 4-sets with two removable points. -/
theorem p386_C0_of (n T P : ℕ)
    (h2 : ∀ S ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard 4,
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S ≤ 2)
    (h3 : (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 3).filter
      fun t => ¬ OMA.S_oeis_a296999.Admissible t).card = 2 * n * T)
    (h4 : (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter fun S =>
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2).card =
        2 * n * P)
    (hT : n < 3 → T = 0) :
    p386_fix n 0 + 2 * n * T * (n * n) = (n * n).choose 4 + 2 * n * P + 6 * n * T := by
  have hdc := p386_dc (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t)
    Finset.univ h2
  rw [h3, h4, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hdc
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n)).powersetCard 4) OMA.S_oeis_a296999.Admissible
  rw [← p386_fix0_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hsplit
  have hbad : (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S) =
      ((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter fun S =>
        1 ≤ p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S :=
    Finset.filter_congr (fun S hS => p386_bad_iff n S (Finset.mem_powersetCard.mp hS).2)
  rw [hbad] at hsplit
  by_cases hn : n < 3
  · have hT0 := hT hn
    subst hT0
    simp only [mul_zero, zero_mul, add_zero] at hdc ⊢
    omega
  · have h9 : 3 ≤ n * n := le_trans (by omega) (Nat.le_mul_self n)
    have hs : 2 * n * T * (n * n - 3) + 2 * n * T * 3 = 2 * n * T * (n * n) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h9]
    have e6 : 6 * n * T = 2 * n * T * 3 := by ring
    omega

/-- The invariant sets with four points on the middle row are the 4-subsets of the middle row. -/
theorem p386_J40_eq (n : ℕ) :
    p386_J (p386_act n 5) (p386_mid n) (p386_low n) 4 0 = (p386_mid n).powersetCard 4 := by
  ext S
  rw [p386_mem_J, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hinv, h4, h0⟩
    have hPhi := p386_Phi_inter _ _ _ (p386_ax_data n) S hinv
    rw [Finset.card_eq_zero.mp h0] at hPhi
    have hc := p386_inv_card _ _ _ (p386_ax_data n) S hinv
    refine ⟨fun z hz => ?_, by omega⟩
    rw [← hPhi, p386_mem_Phi] at hz
    rcases hz with h1 | h1 | ⟨q, hq, _⟩
    · exact (Finset.mem_inter.mp h1).2
    · exact absurd h1 (Finset.notMem_empty z)
    · exact absurd hq (Finset.notMem_empty q)
  · rintro ⟨hsub, hc⟩
    have hd := p386_ax_data n
    refine ⟨p386_inv_of_step _ hd.1 _ (fun p hp => ?_), ?_, ?_⟩
    · rw [hd.2.2.1 p (hsub hp)]
      exact hp
    · rw [Finset.inter_eq_left.mpr hsub]
      exact hc
    · exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (fun x hx =>
        hd.2.2.2.2 x (Finset.mem_inter.mp hx).2 (hsub (Finset.mem_inter.mp hx).1)))

/-- (R2) from three facts about the middle row: at most two removable points, the number `T` of
non-admissible 3-sets and the number `P` of 4-sets with two removable points. -/
theorem p386_R2_of (n : ℕ) (ho : n % 2 = 1) (T P : ℕ)
    (h2 : ∀ S ∈ (p386_mid n).powersetCard 4,
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S ≤ 2)
    (h3 : (((p386_mid n).powersetCard 3).filter
      fun t => ¬ OMA.S_oeis_a296999.Admissible t).card = T)
    (h4 : (((p386_mid n).powersetCard 4).filter fun S =>
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2).card = P)
    (hT : n < 3 → T = 0) :
    ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 4 0).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card + P + 3 * T = T * n := by
  have hdc := p386_dc (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t)
    (p386_mid n) h2
  rw [h3, h4, p386_mid_card_odd n ho] at hdc
  have hbad : (((p386_mid n).powersetCard 4).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S) =
      ((p386_mid n).powersetCard 4).filter fun S =>
        1 ≤ p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S :=
    Finset.filter_congr (fun S hS => p386_bad_iff n S (Finset.mem_powersetCard.mp hS).2)
  rw [p386_J40_eq, hbad]
  by_cases hn : n < 3
  · have hT0 := hT hn
    subst hT0
    simp only [zero_mul, mul_zero, add_zero] at hdc ⊢
    omega
  · have hs : T * (n - 3) + T * 3 = T * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega

/-! ### Non-admissible 3-sets -/

/-- Three points of the column `j` at the positions `a`, `a + d`, `a + 2 d`. -/
def p386_triC (n j a d : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2.val = j ∧
    (p.1.val = a ∨ p.1.val = a + d ∨ p.1.val = a + 2 * d)

theorem p386_mem_triC (n j a d : ℕ) (p : Fin n × Fin n) : p ∈ p386_triC n j a d ↔ p.2.val = j ∧
    (p.1.val = a ∨ p.1.val = a + d ∨ p.1.val = a + 2 * d) := by
  unfold p386_triC
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_triC_elts (n j a d : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    ∃ e1 e2 e3 : Fin n × Fin n, p386_triC n j a d = {e1, e2, e3} ∧
      (e1.2.val = j ∧ e2.2.val = j ∧ e3.2.val = j) ∧
      e1.1.val = a ∧ e2.1.val = a + d ∧ e3.1.val = a + 2 * d := by
  refine ⟨(⟨a, by omega⟩, ⟨j, hj⟩), (⟨a + d, by omega⟩, ⟨j, hj⟩), (⟨a + 2 * d, by omega⟩, ⟨j, hj⟩), ?_, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  ext p
  rw [p386_mem_triC]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  omega

theorem p386_triC_card (n j a d : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    (p386_triC n j a d).card = 3 := by
  obtain ⟨e1, e2, e3, he, _, h1, h2, h3⟩ := p386_triC_elts n j a d hj hd ha
  have a1 : e1 ∉ ({e2, e3} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have a2 : e2 ∉ ({e3} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_singleton]
    rintro rfl
    omega
  rw [he, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_singleton]

theorem p386_triC_bad (n j a d : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    ¬ OMA.S_oeis_a296999.Admissible (p386_triC n j a d) := by
  obtain ⟨e1, e2, e3, he, ⟨g1, g2, g3⟩, h1, h2, h3⟩ := p386_triC_elts n j a d hj hd ha
  intro hA
  have m1 : e1 ∈ p386_triC n j a d := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_triC n j a d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_triC n j a d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne : e1 ≠ e3 := by
    rintro rfl
    omega
  exact (hA e1 m1 e2 m2 e3 m3 hne).2 ⟨Fin.ext (by omega), Fin.ext (by omega), by omega⟩

theorem p386_triC_inj (n j a d j' a' d' : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n)
    (hd' : 1 ≤ d') (h : p386_triC n j a d = p386_triC n j' a' d') : j = j' ∧ a = a' ∧ d = d' := by
  obtain ⟨e1, e2, e3, he, ⟨g1, g2, g3⟩, h1, h2, h3⟩ := p386_triC_elts n j a d hj hd ha
  have m1 : e1 ∈ p386_triC n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_triC n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_triC n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [p386_mem_triC] at m1 m2 m3
  omega

/-- Three points of the row `j` at the positions `a`, `a + d`, `a + 2 d`. -/
def p386_triR (n j a d : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val = j ∧
    (p.2.val = a ∨ p.2.val = a + d ∨ p.2.val = a + 2 * d)

theorem p386_mem_triR (n j a d : ℕ) (p : Fin n × Fin n) : p ∈ p386_triR n j a d ↔ p.1.val = j ∧
    (p.2.val = a ∨ p.2.val = a + d ∨ p.2.val = a + 2 * d) := by
  unfold p386_triR
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_triR_elts (n j a d : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    ∃ e1 e2 e3 : Fin n × Fin n, p386_triR n j a d = {e1, e2, e3} ∧
      (e1.1.val = j ∧ e2.1.val = j ∧ e3.1.val = j) ∧
      e1.2.val = a ∧ e2.2.val = a + d ∧ e3.2.val = a + 2 * d := by
  refine ⟨(⟨j, hj⟩, ⟨a, by omega⟩), (⟨j, hj⟩, ⟨a + d, by omega⟩), (⟨j, hj⟩, ⟨a + 2 * d, by omega⟩), ?_, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  ext p
  rw [p386_mem_triR]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  omega

theorem p386_triR_card (n j a d : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    (p386_triR n j a d).card = 3 := by
  obtain ⟨e1, e2, e3, he, _, h1, h2, h3⟩ := p386_triR_elts n j a d hj hd ha
  have a1 : e1 ∉ ({e2, e3} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have a2 : e2 ∉ ({e3} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_singleton]
    rintro rfl
    omega
  rw [he, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_singleton]

theorem p386_triR_bad (n j a d : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    ¬ OMA.S_oeis_a296999.Admissible (p386_triR n j a d) := by
  obtain ⟨e1, e2, e3, he, ⟨g1, g2, g3⟩, h1, h2, h3⟩ := p386_triR_elts n j a d hj hd ha
  intro hA
  have m1 : e1 ∈ p386_triR n j a d := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_triR n j a d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_triR n j a d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne : e1 ≠ e3 := by
    rintro rfl
    omega
  exact (hA e1 m1 e2 m2 e3 m3 hne).1 ⟨Fin.ext (by omega), Fin.ext (by omega), by omega⟩

theorem p386_triR_inj (n j a d j' a' d' : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n)
    (hd' : 1 ≤ d') (h : p386_triR n j a d = p386_triR n j' a' d') : j = j' ∧ a = a' ∧ d = d' := by
  obtain ⟨e1, e2, e3, he, ⟨g1, g2, g3⟩, h1, h2, h3⟩ := p386_triR_elts n j a d hj hd ha
  have m1 : e1 ∈ p386_triR n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_triR n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_triR n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [p386_mem_triR] at m1 m2 m3
  omega

theorem p386_triC_ne_triR (n j a d j' a' d' : ℕ) (hj : j < n) (hd : 1 ≤ d) (ha : a + 2 * d < n) :
    p386_triC n j a d ≠ p386_triR n j' a' d' := by
  intro h
  obtain ⟨e1, e2, e3, he, _, h1, h2, h3⟩ := p386_triC_elts n j a d hj hd ha
  have m1 : e1 ∈ p386_triR n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_triR n j' a' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rw [p386_mem_triR] at m1 m2
  omega

/-- A non-admissible 3-set consists of three points in arithmetic progression on a column or row. -/
theorem p386_tri_struct (n : ℕ) (t : Finset (Fin n × Fin n)) (hc : t.card = 3)
    (hb : ¬ OMA.S_oeis_a296999.Admissible t) :
    ∃ j a d : ℕ, j < n ∧ 1 ≤ d ∧ a + 2 * d < n ∧
      (t = p386_triC n j a d ∨ t = p386_triR n j a d) := by
  obtain ⟨p, hp, q, hq, r, hr, hne, hbad⟩ := p386_not_adm n t hb
  have hne' : ¬ (p.1.val = r.1.val ∧ p.2.val = r.2.val) :=
    fun h => hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have b1 := p.1.isLt
  have b2 := p.2.isLt
  have b3 := r.1.isLt
  have b4 := r.2.isLt
  simp only [Fin.ext_iff] at hbad
  have hpq : ¬ (p.1.val = q.1.val ∧ p.2.val = q.2.val) := by omega
  have hqr : ¬ (q.1.val = r.1.val ∧ q.2.val = r.2.val) := by omega
  have hpq' : p ≠ q := fun h => hpq ⟨by rw [h], by rw [h]⟩
  have hqr' : q ≠ r := fun h => hqr ⟨by rw [h], by rw [h]⟩
  have hsub : ({p, q, r} : Finset (Fin n × Fin n)) ⊆ t := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h
    · rw [h]
      exact hp
    · rw [h]
      exact hq
    · rw [h]
      exact hr
  have h3 : ({p, q, r} : Finset (Fin n × Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, r, hpq', hne, hqr', rfl⟩
  have ht : t = {p, q, r} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rcases hbad with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · by_cases hlt : p.2.val < r.2.val
    · refine ⟨q.1.val, p.2.val, q.2.val - p.2.val, q.1.isLt, by omega, by omega, Or.inr ?_⟩
      rw [ht]
      ext z
      rw [p386_mem_triR]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      omega
    · refine ⟨q.1.val, r.2.val, q.2.val - r.2.val, q.1.isLt, by omega, by omega, Or.inr ?_⟩
      rw [ht]
      ext z
      rw [p386_mem_triR]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      omega
  · by_cases hlt : p.1.val < r.1.val
    · refine ⟨q.2.val, p.1.val, q.1.val - p.1.val, q.2.isLt, by omega, by omega, Or.inl ?_⟩
      rw [ht]
      ext z
      rw [p386_mem_triC]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      omega
    · refine ⟨q.2.val, r.1.val, q.1.val - r.1.val, q.2.isLt, by omega, by omega, Or.inl ?_⟩
      rw [ht]
      ext z
      rw [p386_mem_triC]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      omega

/-- The pairs `(h, a)` with `a + d (h + 1) < n`. -/
def p386_I (d n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun x => x.2 + d * (x.1 + 1) < n

theorem p386_mem_I (d n : ℕ) (x : ℕ × ℕ) :
    x ∈ p386_I d n ↔ (x.1 < n ∧ x.2 < n) ∧ x.2 + d * (x.1 + 1) < n := by
  unfold p386_I
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]

theorem p386_I_card (d n : ℕ) :
    (p386_I d n).card = ∑ h ∈ Finset.range n, (n - d * (h + 1)) := by
  unfold p386_I
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [← Finset.card_filter]
  have e : ((Finset.range n).filter fun a => a + d * (h + 1) < n) =
      Finset.range (n - d * (h + 1)) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  exact (congrArg Finset.card e).trans (Finset.card_range _)

/-- (g3u) The number of non-admissible 3-sets of the grid. -/
theorem p386_g3u (n : ℕ) :
    (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 3).filter
      fun t => ¬ OMA.S_oeis_a296999.Admissible t).card = 2 * n * ∑ h ∈ Finset.range n, (n - 2 * (h + 1)) := by
  have e : (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 3).filter
      fun t => ¬ OMA.S_oeis_a296999.Admissible t) =
      (Finset.range n ×ˢ p386_I 2 n).image
          (fun x : ℕ × ℕ × ℕ => p386_triC n x.1 x.2.2 (x.2.1 + 1)) ∪
        (Finset.range n ×ˢ p386_I 2 n).image
          (fun x : ℕ × ℕ × ℕ => p386_triR n x.1 x.2.2 (x.2.1 + 1)) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hc⟩, hb⟩
      obtain ⟨j, a, d, hj, hd, ha, ht⟩ := p386_tri_struct n t hc hb
      have hI : (j, (d - 1, a)) ∈ Finset.range n ×ˢ p386_I 2 n := by
        rw [Finset.mem_product, Finset.mem_range, p386_mem_I]
        dsimp only
        omega
      rcases ht with ht | ht
      · refine Or.inl ⟨(j, (d - 1, a)), hI, ?_⟩
        rw [ht]
        show p386_triC n j a (d - 1 + 1) = p386_triC n j a d
        rw [Nat.sub_add_cancel hd]
      · refine Or.inr ⟨(j, (d - 1, a)), hI, ?_⟩
        rw [ht]
        show p386_triR n j a (d - 1 + 1) = p386_triR n j a d
        rw [Nat.sub_add_cancel hd]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rw [Finset.mem_product, Finset.mem_range, p386_mem_I] at hx
        exact ⟨⟨Finset.subset_univ _, p386_triC_card n x.1 x.2.2 (x.2.1 + 1) hx.1 (by omega)
          (by omega)⟩, p386_triC_bad n x.1 x.2.2 (x.2.1 + 1) hx.1 (by omega) (by omega)⟩
      · rw [Finset.mem_product, Finset.mem_range, p386_mem_I] at hx
        exact ⟨⟨Finset.subset_univ _, p386_triR_card n x.1 x.2.2 (x.2.1 + 1) hx.1 (by omega)
          (by omega)⟩, p386_triR_bad n x.1 x.2.2 (x.2.1 + 1) hx.1 (by omega) (by omega)⟩
  have i1 : Set.InjOn (fun x : ℕ × ℕ × ℕ => p386_triC n x.1 x.2.2 (x.2.1 + 1))
      ((Finset.range n ×ˢ p386_I 2 n : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro x hx y _ hxy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, p386_mem_I] at hx
    have h1 := p386_triC_inj n x.1 x.2.2 (x.2.1 + 1) y.1 y.2.2 (y.2.1 + 1) hx.1 (by omega)
      (by omega) (by omega) hxy
    exact Prod.ext h1.1 (Prod.ext (by omega) h1.2.1)
  have i2 : Set.InjOn (fun x : ℕ × ℕ × ℕ => p386_triR n x.1 x.2.2 (x.2.1 + 1))
      ((Finset.range n ×ˢ p386_I 2 n : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro x hx y _ hxy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, p386_mem_I] at hx
    have h1 := p386_triR_inj n x.1 x.2.2 (x.2.1 + 1) y.1 y.2.2 (y.2.1 + 1) hx.1 (by omega)
      (by omega) (by omega) hxy
    exact Prod.ext h1.1 (Prod.ext (by omega) h1.2.1)
  have dj : Disjoint ((Finset.range n ×ˢ p386_I 2 n).image
        (fun x : ℕ × ℕ × ℕ => p386_triC n x.1 x.2.2 (x.2.1 + 1)))
      ((Finset.range n ×ˢ p386_I 2 n).image
        (fun x : ℕ × ℕ × ℕ => p386_triR n x.1 x.2.2 (x.2.1 + 1))) := by
    rw [Finset.disjoint_left]
    intro t h1' h2'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2'
    rw [Finset.mem_product, Finset.mem_range, p386_mem_I] at hx
    exact p386_triC_ne_triR n x.1 x.2.2 (x.2.1 + 1) y.1 y.2.2 (y.2.1 + 1) hx.1 (by omega)
      (by omega) hy.symm
  rw [e, Finset.card_union_of_disjoint dj, Finset.card_image_of_injOn i1,
    Finset.card_image_of_injOn i2, Finset.card_product, Finset.card_range, p386_I_card]
  ring

/-- (g3m) The number of non-admissible 3-subsets of the middle row. -/
theorem p386_g3m (n : ℕ) (ho : n % 2 = 1) :
    (((p386_mid n).powersetCard 3).filter
      fun t => ¬ OMA.S_oeis_a296999.Admissible t).card = ∑ h ∈ Finset.range n, (n - 2 * (h + 1)) := by
  have e : (((p386_mid n).powersetCard 3).filter fun t => ¬ OMA.S_oeis_a296999.Admissible t) =
      (p386_I 2 n).image (fun x : ℕ × ℕ => p386_triR n (n / 2) x.2 (x.1 + 1)) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hc⟩, hb⟩
      obtain ⟨j, a, d, hj, hd, ha, ht⟩ := p386_tri_struct n t hc hb
      rcases ht with ht | ht
      · exfalso
        obtain ⟨e1, e2, e3, he, _, h1, h2, h3⟩ := p386_triC_elts n j a d hj hd ha
        have m1 : e1 ∈ p386_mid n := hsub (by
          rw [ht, he]
          exact Finset.mem_insert_self _ _)
        have m2 : e2 ∈ p386_mid n := hsub (by
          rw [ht, he]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        unfold p386_mid at m1 m2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
        omega
      · obtain ⟨e1, e2, e3, he, ⟨g1, _, _⟩, h1, h2, h3⟩ := p386_triR_elts n j a d hj hd ha
        have m1 : e1 ∈ p386_mid n := hsub (by
          rw [ht, he]
          exact Finset.mem_insert_self _ _)
        unfold p386_mid at m1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1
        have hj' : j = n / 2 := by omega
        refine ⟨(d - 1, a), ?_, ?_⟩
        · rw [p386_mem_I]
          dsimp only
          omega
        · rw [ht, hj']
          show p386_triR n (n / 2) a (d - 1 + 1) = p386_triR n (n / 2) a d
          rw [Nat.sub_add_cancel hd]
    · rintro ⟨x, hx, rfl⟩
      rw [p386_mem_I] at hx
      refine ⟨⟨?_, p386_triR_card n (n / 2) x.2 (x.1 + 1) (by omega) (by omega) (by omega)⟩,
        p386_triR_bad n (n / 2) x.2 (x.1 + 1) (by omega) (by omega) (by omega)⟩
      intro z hz
      rw [p386_mem_triR] at hz
      unfold p386_mid
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have i1 : Set.InjOn (fun x : ℕ × ℕ => p386_triR n (n / 2) x.2 (x.1 + 1))
      ((p386_I 2 n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx y _ hxy
    rw [Finset.mem_coe, p386_mem_I] at hx
    have h1 := p386_triR_inj n (n / 2) x.2 (x.1 + 1) (n / 2) y.2 (y.1 + 1) (by omega) (by omega)
      (by omega) (by omega) hxy
    exact Prod.ext (by omega) h1.2.1
  rw [e, Finset.card_image_of_injOn i1, p386_I_card]

/-! ### (g2) At most two removable points -/

theorem p386_ar_g2 (c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) :
    (c2 = c3 ∧ c3 = c4 ∧ (r2 + r3 = 2 * r4 ∨ r2 + r4 = 2 * r3 ∨ r3 + r4 = 2 * r2) ∨
      r2 = r3 ∧ r3 = r4 ∧ (c2 + c3 = 2 * c4 ∨ c2 + c4 = 2 * c3 ∨ c3 + c4 = 2 * c2)) →
    (c1 = c3 ∧ c3 = c4 ∧ (r1 + r3 = 2 * r4 ∨ r1 + r4 = 2 * r3 ∨ r3 + r4 = 2 * r1) ∨
      r1 = r3 ∧ r3 = r4 ∧ (c1 + c3 = 2 * c4 ∨ c1 + c4 = 2 * c3 ∨ c3 + c4 = 2 * c1)) →
    (c1 = c2 ∧ c2 = c4 ∧ (r1 + r2 = 2 * r4 ∨ r1 + r4 = 2 * r2 ∨ r2 + r4 = 2 * r1) ∨
      r1 = r2 ∧ r2 = r4 ∧ (c1 + c2 = 2 * c4 ∨ c1 + c4 = 2 * c2 ∨ c2 + c4 = 2 * c1)) →
    ¬ (r1 = r2 ∧ c1 = c2) →
    ¬ (r1 = r3 ∧ c1 = c3) →
    ¬ (r1 = r4 ∧ c1 = c4) →
    ¬ (r2 = r3 ∧ c2 = c3) →
    ¬ (r2 = r4 ∧ c2 = c4) →
    ¬ (r3 = r4 ∧ c3 = c4) →
    False := by
  intro k1 k2 k3 d12 d13 d14 d23 d24 d34
  rcases k1 with ⟨a1, a2, q1⟩ | ⟨a1, a2, q1⟩ <;> rcases k2 with ⟨b1, b2, q2⟩ | ⟨b1, b2, q2⟩ <;>
    rcases k3 with ⟨e1, e2, q3⟩ | ⟨e1, e2, q3⟩ <;> omega

/-- Three distinct points of a non-admissible 3-set lie on one column or one row and one of them
is the midpoint of the other two. -/
theorem p386_tri_mid (n : ℕ) (t : Finset (Fin n × Fin n)) (hc : t.card = 3)
    (hb : ¬ OMA.S_oeis_a296999.Admissible t) (u v w : Fin n × Fin n) (hu : u ∈ t) (hv : v ∈ t)
    (hw : w ∈ t) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (u.2.val = v.2.val ∧ v.2.val = w.2.val ∧
        (u.1.val + v.1.val = 2 * w.1.val ∨ u.1.val + w.1.val = 2 * v.1.val ∨ v.1.val + w.1.val = 2 * u.1.val)) ∨
      (u.1.val = v.1.val ∧ v.1.val = w.1.val ∧
        (u.2.val + v.2.val = 2 * w.2.val ∨ u.2.val + w.2.val = 2 * v.2.val ∨ v.2.val + w.2.val = 2 * u.2.val)) := by
  have d1 : ¬ (u.1.val = v.1.val ∧ u.2.val = v.2.val) :=
    fun h => huv (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have d2 : ¬ (u.1.val = w.1.val ∧ u.2.val = w.2.val) :=
    fun h => huw (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have d3 : ¬ (v.1.val = w.1.val ∧ v.2.val = w.2.val) :=
    fun h => hvw (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  obtain ⟨j, a, d, hj, hd, ha, ht⟩ := p386_tri_struct n t hc hb
  rcases ht with ht | ht
  · rw [ht, p386_mem_triC] at hu hv hw
    omega
  · rw [ht, p386_mem_triR] at hu hv hw
    omega

theorem p386_c_bad (n : ℕ) (S : Finset (Fin n × Fin n)) :
    p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S =
      (S.filter fun x => ¬ OMA.S_oeis_a296999.Admissible (S.erase x)).card := rfl

/-- (g2) No 4-set has more than two points whose removal leaves a non-admissible 3-set. -/
theorem p386_g2 (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4) :
    p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S ≤ 2 := by
  by_contra hcon
  rw [p386_c_bad] at hcon
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ _ from Nat.succ_le_of_lt (Nat.lt_of_not_le hcon))
  obtain ⟨x1, x2, x3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp htc
  have m1 := Finset.mem_filter.mp (hts (Finset.mem_insert_self _ _))
  have m2 := Finset.mem_filter.mp (hts (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have m3 := Finset.mem_filter.mp (hts (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))))
  have hx : ∃ x4 ∈ S, x4 ∉ ({x1, x2, x3} : Finset (Fin n × Fin n)) := by
    by_contra hno
    have hsub : S ⊆ {x1, x2, x3} := by
      intro x hx
      by_contra hnot
      exact hno ⟨x, hx, hnot⟩
    have h1 := Finset.card_le_card hsub
    omega
  obtain ⟨x4, h4S, h4⟩ := hx
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h4
  have h14 : x1 ≠ x4 := fun h => h4 (Or.inl h.symm)
  have h24 : x2 ≠ x4 := fun h => h4 (Or.inr (Or.inl h.symm))
  have h34 : x3 ≠ x4 := fun h => h4 (Or.inr (Or.inr h.symm))
  have e1 : (S.erase x1).card = 3 := by rw [Finset.card_erase_of_mem m1.1, hc]
  have e2 : (S.erase x2).card = 3 := by rw [Finset.card_erase_of_mem m2.1, hc]
  have e3 : (S.erase x3).card = 3 := by rw [Finset.card_erase_of_mem m3.1, hc]
  have k1 := p386_tri_mid n (S.erase x1) e1 m1.2 x2 x3 x4
    (Finset.mem_erase.mpr ⟨h12.symm, m2.1⟩) (Finset.mem_erase.mpr ⟨h13.symm, m3.1⟩)
    (Finset.mem_erase.mpr ⟨h14.symm, h4S⟩) h23 h24 h34
  have k2 := p386_tri_mid n (S.erase x2) e2 m2.2 x1 x3 x4
    (Finset.mem_erase.mpr ⟨h12, m1.1⟩) (Finset.mem_erase.mpr ⟨h23.symm, m3.1⟩)
    (Finset.mem_erase.mpr ⟨h24.symm, h4S⟩) h13 h14 h34
  have k3 := p386_tri_mid n (S.erase x3) e3 m3.2 x1 x2 x4
    (Finset.mem_erase.mpr ⟨h13, m1.1⟩) (Finset.mem_erase.mpr ⟨h23, m2.1⟩)
    (Finset.mem_erase.mpr ⟨h34.symm, h4S⟩) h12 h14 h24
  exact p386_ar_g2 x1.2.val x2.2.val x3.2.val x4.2.val x1.1.val x2.1.val x3.1.val x4.1.val
    k1 k2 k3
    (fun h => h12 (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    (fun h => h13 (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    (fun h => h14 (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    (fun h => h23 (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    (fun h => h24 (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    (fun h => h34 (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))

/-! ### 4-sets with exactly two removable points -/

theorem p386_sort2 (p q : ℕ) (h : p ≠ q) :
    ∃ lo hi : ℕ, lo < hi ∧ (lo = p ∧ hi = q ∨ lo = q ∧ hi = p) := by
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · exact ⟨p, q, h1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨q, p, h1, Or.inr ⟨rfl, rfl⟩⟩

/-- Four distinct numbers can be listed in increasing order. -/
theorem p386_sort4 (p1 p2 p3 p4 : ℕ) (n12 : p1 ≠ p2) (n13 : p1 ≠ p3) (n14 : p1 ≠ p4)
    (n23 : p2 ≠ p3) (n24 : p2 ≠ p4) (n34 : p3 ≠ p4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
      ∀ z : ℕ, (z = p1 ∨ z = p2 ∨ z = p3 ∨ z = p4) ↔ (z = a ∨ z = b ∨ z = c ∨ z = d) := by
  obtain ⟨l1, h1, o1, f1⟩ := p386_sort2 p1 p2 n12
  obtain ⟨l2, h2, o2, f2⟩ := p386_sort2 p3 p4 n34
  obtain ⟨a, m1, o3, f3⟩ := p386_sort2 l1 l2 (by omega)
  obtain ⟨m2, d, o4, f4⟩ := p386_sort2 h1 h2 (by omega)
  obtain ⟨b, c, o5, f5⟩ := p386_sort2 m1 m2 (by omega)
  exact ⟨a, b, c, d, by omega, by omega, by omega, fun z => by omega⟩

theorem p386_ar_line2 (c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) :
    (c2 = c3 ∧ c3 = c4 ∧ (r2 + r3 = 2 * r4 ∨ r2 + r4 = 2 * r3 ∨ r3 + r4 = 2 * r2) ∨
      r2 = r3 ∧ r3 = r4 ∧ (c2 + c3 = 2 * c4 ∨ c2 + c4 = 2 * c3 ∨ c3 + c4 = 2 * c2)) →
    (c1 = c3 ∧ c3 = c4 ∧ (r1 + r3 = 2 * r4 ∨ r1 + r4 = 2 * r3 ∨ r3 + r4 = 2 * r1) ∨
      r1 = r3 ∧ r3 = r4 ∧ (c1 + c3 = 2 * c4 ∨ c1 + c4 = 2 * c3 ∨ c3 + c4 = 2 * c1)) →
    ¬ (r3 = r4 ∧ c3 = c4) →
    (c1 = c3 ∧ c2 = c3 ∧ c3 = c4) ∨ (r1 = r3 ∧ r2 = r3 ∧ r3 = r4) := by
  intros
  omega

theorem p386_erase_badC (n : ℕ) (S : Finset (Fin n × Fin n)) (x u v w : Fin n × Fin n)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (xu : u ≠ x) (xv : v ≠ x) (xw : w ≠ x)
    (h1 : u.2.val = v.2.val) (h2 : w.2.val = v.2.val)
    (h3 : u.1.val + w.1.val = 2 * v.1.val) (h4 : u.1.val < w.1.val) :
    ¬ OMA.S_oeis_a296999.Admissible (S.erase x) := by
  intro hA
  have hne : u ≠ w := fun h => by
    have h' : u.1.val = w.1.val := by rw [h]
    omega
  exact (hA u (Finset.mem_erase.mpr ⟨xu, hu⟩) v (Finset.mem_erase.mpr ⟨xv, hv⟩) w
    (Finset.mem_erase.mpr ⟨xw, hw⟩) hne).2 ⟨Fin.ext h1, Fin.ext h2, h3⟩

/-- Removing `x` leaves a non-admissible set iff the other three points, at increasing positions
on one column, are in arithmetic progression. -/
theorem p386_relC (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (x u v w : Fin n × Fin n) (hx : x ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (xu : u ≠ x) (xv : v ≠ x) (xw : w ≠ x)
    (h1 : u.2.val = v.2.val) (h2 : w.2.val = v.2.val)
    (l1 : u.1.val < v.1.val) (l2 : v.1.val < w.1.val) :
    ¬ OMA.S_oeis_a296999.Admissible (S.erase x) ↔ u.1.val + w.1.val = 2 * v.1.val := by
  constructor
  · intro hb
    have e : (S.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hc]
    have huv : u ≠ v := fun h => by
      have h' : u.1.val = v.1.val := by rw [h]
      omega
    have hvw : v ≠ w := fun h => by
      have h' : v.1.val = w.1.val := by rw [h]
      omega
    have huw : u ≠ w := fun h => by
      have h' : u.1.val = w.1.val := by rw [h]
      omega
    have k := p386_tri_mid n (S.erase x) e hb u v w (Finset.mem_erase.mpr ⟨xu, hu⟩)
      (Finset.mem_erase.mpr ⟨xv, hv⟩) (Finset.mem_erase.mpr ⟨xw, hw⟩) huv huw hvw
    omega
  · intro h3
    exact p386_erase_badC n S x u v w hu hv hw xu xv xw h1 h2 h3 (lt_trans l1 l2)

/-- Four points of a 4-set at increasing positions on one column: exactly two removable points iff
the positions follow one of the three patterns. -/
theorem p386_keyC (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (e1 e2 e3 e4 : Fin n × Fin n) (m1 : e1 ∈ S) (m2 : e2 ∈ S) (m3 : e3 ∈ S) (m4 : e4 ∈ S)
    (y1 : e1.2.val = e2.2.val) (y2 : e2.2.val = e3.2.val) (y3 : e3.2.val = e4.2.val)
    (l1 : e1.1.val < e2.1.val) (l2 : e2.1.val < e3.1.val) (l3 : e3.1.val < e4.1.val) :
    p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2 ↔
      (e1.1.val + e3.1.val = 2 * e2.1.val ∧ e2.1.val + e4.1.val = 2 * e3.1.val ∨ e2.1.val + e4.1.val = 2 * e3.1.val ∧ e1.1.val + e4.1.val = 2 * e2.1.val ∨
      e1.1.val + e3.1.val = 2 * e2.1.val ∧ e1.1.val + e4.1.val = 2 * e3.1.val) := by
  have n12 : e1 ≠ e2 := fun h => by
    have h' : e1.1.val = e2.1.val := by rw [h]
    omega
  have n13 : e1 ≠ e3 := fun h => by
    have h' : e1.1.val = e3.1.val := by rw [h]
    omega
  have n14 : e1 ≠ e4 := fun h => by
    have h' : e1.1.val = e4.1.val := by rw [h]
    omega
  have n23 : e2 ≠ e3 := fun h => by
    have h' : e2.1.val = e3.1.val := by rw [h]
    omega
  have n24 : e2 ≠ e4 := fun h => by
    have h' : e2.1.val = e4.1.val := by rw [h]
    omega
  have n34 : e3 ≠ e4 := fun h => by
    have h' : e3.1.val = e4.1.val := by rw [h]
    omega
  have r1 := p386_relC n S hc e1 e2 e3 e4 m1 m2 m3 m4 n12.symm n13.symm n14.symm y2 y3.symm l2 l3
  have r2 := p386_relC n S hc e2 e1 e3 e4 m2 m1 m3 m4 n12 n23.symm n24.symm (y1.trans y2)
    y3.symm (lt_trans l1 l2) l3
  have r3 := p386_relC n S hc e3 e1 e2 e4 m3 m1 m2 m4 n13 n23 n34.symm y1 (y2.trans y3).symm l1
    (lt_trans l2 l3)
  have r4 := p386_relC n S hc e4 e1 e2 e3 m4 m1 m2 m3 n14 n24 n34 y1 y2.symm l1 l2
  have hS : ∀ x ∈ S, x = e1 ∨ x = e2 ∨ x = e3 ∨ x = e4 := by
    have hsub : ({e1, e2, e3, e4} : Finset (Fin n × Fin n)) ⊆ S := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h] <;> assumption
    have a3 : e3 ∉ ({e4} : Finset (Fin n × Fin n)) := by
      rw [Finset.mem_singleton]
      exact n34
    have a2 : e2 ∉ ({e3, e4} : Finset (Fin n × Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim n23 n24
    have a1 : e1 ∉ ({e2, e3, e4} : Finset (Fin n × Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim n12 (fun h => h.elim n13 n14)
    have h4 : ({e1, e2, e3, e4} : Finset (Fin n × Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
        Finset.card_insert_of_notMem a3, Finset.card_singleton]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    rw [← hEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hx
    exact hx
  have hall : ∀ x ∈ S, ¬ OMA.S_oeis_a296999.Admissible (S.erase x) →
      (x = e1 ∧ e2.1.val + e4.1.val = 2 * e3.1.val) ∨
      (x = e2 ∧ e1.1.val + e4.1.val = 2 * e3.1.val) ∨
      (x = e3 ∧ e1.1.val + e4.1.val = 2 * e2.1.val) ∨
      (x = e4 ∧ e1.1.val + e3.1.val = 2 * e2.1.val) := by
    intro x hx hb
    rcases hS x hx with h | h | h | h
    · rw [h] at hb
      exact Or.inl ⟨h, r1.mp hb⟩
    · rw [h] at hb
      exact Or.inr (Or.inl ⟨h, r2.mp hb⟩)
    · rw [h] at hb
      exact Or.inr (Or.inr (Or.inl ⟨h, r3.mp hb⟩))
    · rw [h] at hb
      exact Or.inr (Or.inr (Or.inr ⟨h, r4.mp hb⟩))
  constructor
  · intro h2
    rw [p386_c_bad] at h2
    obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp
      (lt_of_lt_of_eq (by omega : (1 : ℕ) < 2) h2.symm)
    rw [Finset.mem_filter] at hx hy
    rcases hall x hx.1 hx.2 with ⟨f1, q1⟩ | ⟨f1, q1⟩ | ⟨f1, q1⟩ | ⟨f1, q1⟩ <;>
      rcases hall y hy.1 hy.2 with ⟨f2, q2⟩ | ⟨f2, q2⟩ | ⟨f2, q2⟩ | ⟨f2, q2⟩ <;>
      first
      | exact absurd (f1.trans f2.symm) hxy
      | omega
  · intro hp
    have hle := p386_g2 n S hc
    rw [p386_c_bad] at hle ⊢
    refine le_antisymm hle (Finset.one_lt_card_iff.mpr ?_)
    rcases hp with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact ⟨e1, e4, Finset.mem_filter.mpr ⟨m1, r1.mpr q2⟩, Finset.mem_filter.mpr ⟨m4, r4.mpr q1⟩,
        n14⟩
    · exact ⟨e1, e3, Finset.mem_filter.mpr ⟨m1, r1.mpr q1⟩, Finset.mem_filter.mpr ⟨m3, r3.mpr q2⟩,
        n13⟩
    · exact ⟨e4, e2, Finset.mem_filter.mpr ⟨m4, r4.mpr q1⟩, Finset.mem_filter.mpr ⟨m2, r2.mpr q2⟩,
        n24.symm⟩

/-- The four points of the column `j` at the positions `a`, `b`, `c`, `d`. -/
def p386_quadC (n j a b c d : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2.val = j ∧
    (p.1.val = a ∨ p.1.val = b ∨ p.1.val = c ∨ p.1.val = d)

theorem p386_mem_quadC (n j a b c d : ℕ) (p : Fin n × Fin n) :
    p ∈ p386_quadC n j a b c d ↔ p.2.val = j ∧
      (p.1.val = a ∨ p.1.val = b ∨ p.1.val = c ∨ p.1.val = d) := by
  unfold p386_quadC
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_quadC_elts (n j a b c d : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) :
    ∃ e1 e2 e3 e4 : Fin n × Fin n, p386_quadC n j a b c d = {e1, e2, e3, e4} ∧
      (e1.2.val = j ∧ e2.2.val = j ∧ e3.2.val = j ∧ e4.2.val = j) ∧
      e1.1.val = a ∧ e2.1.val = b ∧ e3.1.val = c ∧ e4.1.val = d := by
  refine ⟨(⟨a, by omega⟩, ⟨j, hj⟩), (⟨b, by omega⟩, ⟨j, hj⟩), (⟨c, by omega⟩, ⟨j, hj⟩),
    (⟨d, by omega⟩, ⟨j, hj⟩), ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  ext p
  rw [p386_mem_quadC]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  omega

theorem p386_quadC_card (n j a b c d : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) : (p386_quadC n j a b c d).card = 4 := by
  obtain ⟨e1, e2, e3, e4, he, _, h1, h2, h3, h4⟩ := p386_quadC_elts n j a b c d hj hab hbc hcd hd
  have a1 : e1 ∉ ({e2, e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> omega
  have a2 : e2 ∉ ({e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have a3 : e3 ∉ ({e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_singleton]
    rintro rfl
    omega
  rw [he, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_insert_of_notMem a3, Finset.card_singleton]

theorem p386_quadC_c (n j a b c d : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) :
    p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) (p386_quadC n j a b c d) = 2 ↔
      (a + c = 2 * b ∧ b + d = 2 * c ∨ b + d = 2 * c ∧ a + d = 2 * b ∨
      a + c = 2 * b ∧ a + d = 2 * c) := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, g3, g4⟩, h1, h2, h3, h4⟩ :=
    p386_quadC_elts n j a b c d hj hab hbc hcd hd
  have m1 : e1 ∈ p386_quadC n j a b c d := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_quadC n j a b c d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_quadC n j a b c d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m4 : e4 ∈ p386_quadC n j a b c d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  have k := p386_keyC n (p386_quadC n j a b c d) (p386_quadC_card n j a b c d hj hab hbc hcd hd)
    e1 e2 e3 e4 m1 m2 m3 m4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4] at k
  exact k

theorem p386_quadC_inj (n j a b c d j' a' b' c' d' : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < n) (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d')
    (h : p386_quadC n j a b c d = p386_quadC n j' a' b' c' d') :
    j = j' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, g3, g4⟩, h1, h2, h3, h4⟩ :=
    p386_quadC_elts n j a b c d hj hab hbc hcd hd
  have m1 : e1 ∈ p386_quadC n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_quadC n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_quadC n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m4 : e4 ∈ p386_quadC n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  rw [p386_mem_quadC] at m1 m2 m3 m4
  omega

theorem p386_erase_badR (n : ℕ) (S : Finset (Fin n × Fin n)) (x u v w : Fin n × Fin n)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (xu : u ≠ x) (xv : v ≠ x) (xw : w ≠ x)
    (h1 : u.1.val = v.1.val) (h2 : w.1.val = v.1.val)
    (h3 : u.2.val + w.2.val = 2 * v.2.val) (h4 : u.2.val < w.2.val) :
    ¬ OMA.S_oeis_a296999.Admissible (S.erase x) := by
  intro hA
  have hne : u ≠ w := fun h => by
    have h' : u.2.val = w.2.val := by rw [h]
    omega
  exact (hA u (Finset.mem_erase.mpr ⟨xu, hu⟩) v (Finset.mem_erase.mpr ⟨xv, hv⟩) w
    (Finset.mem_erase.mpr ⟨xw, hw⟩) hne).1 ⟨Fin.ext h1, Fin.ext h2, h3⟩

/-- Removing `x` leaves a non-admissible set iff the other three points, at increasing positions
on one row, are in arithmetic progression. -/
theorem p386_relR (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (x u v w : Fin n × Fin n) (hx : x ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (xu : u ≠ x) (xv : v ≠ x) (xw : w ≠ x)
    (h1 : u.1.val = v.1.val) (h2 : w.1.val = v.1.val)
    (l1 : u.2.val < v.2.val) (l2 : v.2.val < w.2.val) :
    ¬ OMA.S_oeis_a296999.Admissible (S.erase x) ↔ u.2.val + w.2.val = 2 * v.2.val := by
  constructor
  · intro hb
    have e : (S.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hc]
    have huv : u ≠ v := fun h => by
      have h' : u.2.val = v.2.val := by rw [h]
      omega
    have hvw : v ≠ w := fun h => by
      have h' : v.2.val = w.2.val := by rw [h]
      omega
    have huw : u ≠ w := fun h => by
      have h' : u.2.val = w.2.val := by rw [h]
      omega
    have k := p386_tri_mid n (S.erase x) e hb u v w (Finset.mem_erase.mpr ⟨xu, hu⟩)
      (Finset.mem_erase.mpr ⟨xv, hv⟩) (Finset.mem_erase.mpr ⟨xw, hw⟩) huv huw hvw
    omega
  · intro h3
    exact p386_erase_badR n S x u v w hu hv hw xu xv xw h1 h2 h3 (lt_trans l1 l2)

/-- Four points of a 4-set at increasing positions on one row: exactly two removable points iff
the positions follow one of the three patterns. -/
theorem p386_keyR (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (e1 e2 e3 e4 : Fin n × Fin n) (m1 : e1 ∈ S) (m2 : e2 ∈ S) (m3 : e3 ∈ S) (m4 : e4 ∈ S)
    (y1 : e1.1.val = e2.1.val) (y2 : e2.1.val = e3.1.val) (y3 : e3.1.val = e4.1.val)
    (l1 : e1.2.val < e2.2.val) (l2 : e2.2.val < e3.2.val) (l3 : e3.2.val < e4.2.val) :
    p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2 ↔
      (e1.2.val + e3.2.val = 2 * e2.2.val ∧ e2.2.val + e4.2.val = 2 * e3.2.val ∨ e2.2.val + e4.2.val = 2 * e3.2.val ∧ e1.2.val + e4.2.val = 2 * e2.2.val ∨
      e1.2.val + e3.2.val = 2 * e2.2.val ∧ e1.2.val + e4.2.val = 2 * e3.2.val) := by
  have n12 : e1 ≠ e2 := fun h => by
    have h' : e1.2.val = e2.2.val := by rw [h]
    omega
  have n13 : e1 ≠ e3 := fun h => by
    have h' : e1.2.val = e3.2.val := by rw [h]
    omega
  have n14 : e1 ≠ e4 := fun h => by
    have h' : e1.2.val = e4.2.val := by rw [h]
    omega
  have n23 : e2 ≠ e3 := fun h => by
    have h' : e2.2.val = e3.2.val := by rw [h]
    omega
  have n24 : e2 ≠ e4 := fun h => by
    have h' : e2.2.val = e4.2.val := by rw [h]
    omega
  have n34 : e3 ≠ e4 := fun h => by
    have h' : e3.2.val = e4.2.val := by rw [h]
    omega
  have r1 := p386_relR n S hc e1 e2 e3 e4 m1 m2 m3 m4 n12.symm n13.symm n14.symm y2 y3.symm l2 l3
  have r2 := p386_relR n S hc e2 e1 e3 e4 m2 m1 m3 m4 n12 n23.symm n24.symm (y1.trans y2)
    y3.symm (lt_trans l1 l2) l3
  have r3 := p386_relR n S hc e3 e1 e2 e4 m3 m1 m2 m4 n13 n23 n34.symm y1 (y2.trans y3).symm l1
    (lt_trans l2 l3)
  have r4 := p386_relR n S hc e4 e1 e2 e3 m4 m1 m2 m3 n14 n24 n34 y1 y2.symm l1 l2
  have hS : ∀ x ∈ S, x = e1 ∨ x = e2 ∨ x = e3 ∨ x = e4 := by
    have hsub : ({e1, e2, e3, e4} : Finset (Fin n × Fin n)) ⊆ S := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h] <;> assumption
    have a3 : e3 ∉ ({e4} : Finset (Fin n × Fin n)) := by
      rw [Finset.mem_singleton]
      exact n34
    have a2 : e2 ∉ ({e3, e4} : Finset (Fin n × Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim n23 n24
    have a1 : e1 ∉ ({e2, e3, e4} : Finset (Fin n × Fin n)) := by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim n12 (fun h => h.elim n13 n14)
    have h4 : ({e1, e2, e3, e4} : Finset (Fin n × Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
        Finset.card_insert_of_notMem a3, Finset.card_singleton]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    rw [← hEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hx
    exact hx
  have hall : ∀ x ∈ S, ¬ OMA.S_oeis_a296999.Admissible (S.erase x) →
      (x = e1 ∧ e2.2.val + e4.2.val = 2 * e3.2.val) ∨
      (x = e2 ∧ e1.2.val + e4.2.val = 2 * e3.2.val) ∨
      (x = e3 ∧ e1.2.val + e4.2.val = 2 * e2.2.val) ∨
      (x = e4 ∧ e1.2.val + e3.2.val = 2 * e2.2.val) := by
    intro x hx hb
    rcases hS x hx with h | h | h | h
    · rw [h] at hb
      exact Or.inl ⟨h, r1.mp hb⟩
    · rw [h] at hb
      exact Or.inr (Or.inl ⟨h, r2.mp hb⟩)
    · rw [h] at hb
      exact Or.inr (Or.inr (Or.inl ⟨h, r3.mp hb⟩))
    · rw [h] at hb
      exact Or.inr (Or.inr (Or.inr ⟨h, r4.mp hb⟩))
  constructor
  · intro h2
    rw [p386_c_bad] at h2
    obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp
      (lt_of_lt_of_eq (by omega : (1 : ℕ) < 2) h2.symm)
    rw [Finset.mem_filter] at hx hy
    rcases hall x hx.1 hx.2 with ⟨f1, q1⟩ | ⟨f1, q1⟩ | ⟨f1, q1⟩ | ⟨f1, q1⟩ <;>
      rcases hall y hy.1 hy.2 with ⟨f2, q2⟩ | ⟨f2, q2⟩ | ⟨f2, q2⟩ | ⟨f2, q2⟩ <;>
      first
      | exact absurd (f1.trans f2.symm) hxy
      | omega
  · intro hp
    have hle := p386_g2 n S hc
    rw [p386_c_bad] at hle ⊢
    refine le_antisymm hle (Finset.one_lt_card_iff.mpr ?_)
    rcases hp with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact ⟨e1, e4, Finset.mem_filter.mpr ⟨m1, r1.mpr q2⟩, Finset.mem_filter.mpr ⟨m4, r4.mpr q1⟩,
        n14⟩
    · exact ⟨e1, e3, Finset.mem_filter.mpr ⟨m1, r1.mpr q1⟩, Finset.mem_filter.mpr ⟨m3, r3.mpr q2⟩,
        n13⟩
    · exact ⟨e4, e2, Finset.mem_filter.mpr ⟨m4, r4.mpr q1⟩, Finset.mem_filter.mpr ⟨m2, r2.mpr q2⟩,
        n24.symm⟩

/-- The four points of the row `j` at the positions `a`, `b`, `c`, `d`. -/
def p386_quadR (n j a b c d : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val = j ∧
    (p.2.val = a ∨ p.2.val = b ∨ p.2.val = c ∨ p.2.val = d)

theorem p386_mem_quadR (n j a b c d : ℕ) (p : Fin n × Fin n) :
    p ∈ p386_quadR n j a b c d ↔ p.1.val = j ∧
      (p.2.val = a ∨ p.2.val = b ∨ p.2.val = c ∨ p.2.val = d) := by
  unfold p386_quadR
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem p386_quadR_elts (n j a b c d : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) :
    ∃ e1 e2 e3 e4 : Fin n × Fin n, p386_quadR n j a b c d = {e1, e2, e3, e4} ∧
      (e1.1.val = j ∧ e2.1.val = j ∧ e3.1.val = j ∧ e4.1.val = j) ∧
      e1.2.val = a ∧ e2.2.val = b ∧ e3.2.val = c ∧ e4.2.val = d := by
  refine ⟨(⟨j, hj⟩, ⟨a, by omega⟩), (⟨j, hj⟩, ⟨b, by omega⟩), (⟨j, hj⟩, ⟨c, by omega⟩),
    (⟨j, hj⟩, ⟨d, by omega⟩), ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  ext p
  rw [p386_mem_quadR]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  omega

theorem p386_quadR_card (n j a b c d : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) : (p386_quadR n j a b c d).card = 4 := by
  obtain ⟨e1, e2, e3, e4, he, _, h1, h2, h3, h4⟩ := p386_quadR_elts n j a b c d hj hab hbc hcd hd
  have a1 : e1 ∉ ({e2, e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> omega
  have a2 : e2 ∉ ({e3, e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  have a3 : e3 ∉ ({e4} : Finset (Fin n × Fin n)) := by
    rw [Finset.mem_singleton]
    rintro rfl
    omega
  rw [he, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
    Finset.card_insert_of_notMem a3, Finset.card_singleton]

theorem p386_quadR_c (n j a b c d : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) :
    p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) (p386_quadR n j a b c d) = 2 ↔
      (a + c = 2 * b ∧ b + d = 2 * c ∨ b + d = 2 * c ∧ a + d = 2 * b ∨
      a + c = 2 * b ∧ a + d = 2 * c) := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, g3, g4⟩, h1, h2, h3, h4⟩ :=
    p386_quadR_elts n j a b c d hj hab hbc hcd hd
  have m1 : e1 ∈ p386_quadR n j a b c d := by
    rw [he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_quadR n j a b c d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_quadR n j a b c d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m4 : e4 ∈ p386_quadR n j a b c d := by
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  have k := p386_keyR n (p386_quadR n j a b c d) (p386_quadR_card n j a b c d hj hab hbc hcd hd)
    e1 e2 e3 e4 m1 m2 m3 m4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4] at k
  exact k

theorem p386_quadR_inj (n j a b c d j' a' b' c' d' : ℕ) (hj : j < n) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < n) (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d')
    (h : p386_quadR n j a b c d = p386_quadR n j' a' b' c' d') :
    j = j' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨e1, e2, e3, e4, he, ⟨g1, g2, g3, g4⟩, h1, h2, h3, h4⟩ :=
    p386_quadR_elts n j a b c d hj hab hbc hcd hd
  have m1 : e1 ∈ p386_quadR n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_quadR n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : e3 ∈ p386_quadR n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m4 : e4 ∈ p386_quadR n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  rw [p386_mem_quadR] at m1 m2 m3 m4
  omega

theorem p386_quadC_ne_quadR (n j a b c d j' a' b' c' d' : ℕ) (hj : j < n) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < n) :
    p386_quadC n j a b c d ≠ p386_quadR n j' a' b' c' d' := by
  intro h
  obtain ⟨e1, e2, e3, e4, he, _, h1, h2, _, _⟩ := p386_quadC_elts n j a b c d hj hab hbc hcd hd
  have m1 : e1 ∈ p386_quadR n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ p386_quadR n j' a' b' c' d' := by
    rw [← h, he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rw [p386_mem_quadR] at m1 m2
  omega

/-- The four points of a 4-set with two removable points: they lie on one column or one row. -/
theorem p386_quad_pts (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (h2 : p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2) :
    ∃ x1 x2 x3 x4 : Fin n × Fin n, (∀ z, z ∈ S ↔ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4) ∧
      ¬ (x1.1.val = x2.1.val ∧ x1.2.val = x2.2.val) ∧ ¬ (x1.1.val = x3.1.val ∧ x1.2.val = x3.2.val) ∧
      ¬ (x1.1.val = x4.1.val ∧ x1.2.val = x4.2.val) ∧ ¬ (x2.1.val = x3.1.val ∧ x2.2.val = x3.2.val) ∧
      ¬ (x2.1.val = x4.1.val ∧ x2.2.val = x4.2.val) ∧ ¬ (x3.1.val = x4.1.val ∧ x3.2.val = x4.2.val) ∧
      ((x1.2.val = x3.2.val ∧ x2.2.val = x3.2.val ∧ x3.2.val = x4.2.val) ∨
        (x1.1.val = x3.1.val ∧ x2.1.val = x3.1.val ∧ x3.1.val = x4.1.val)) := by
  rw [p386_c_bad] at h2
  obtain ⟨x1, x2, hx1, hx2, h12⟩ := Finset.one_lt_card_iff.mp
    (lt_of_lt_of_eq (by omega : (1 : ℕ) < 2) h2.symm)
  rw [Finset.mem_filter] at hx1 hx2
  have e12 : ((S.erase x1).erase x2).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hx2.1⟩),
      Finset.card_erase_of_mem hx1.1, hc]
  obtain ⟨x3, x4, h34, hE⟩ := Finset.card_eq_two.mp e12
  have m3 : x3 ∈ (S.erase x1).erase x2 := by
    rw [hE]
    exact Finset.mem_insert_self _ _
  have m4 : x4 ∈ (S.erase x1).erase x2 := by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_erase, Finset.mem_erase] at m3 m4
  have e1 : (S.erase x1).card = 3 := by rw [Finset.card_erase_of_mem hx1.1, hc]
  have e2 : (S.erase x2).card = 3 := by rw [Finset.card_erase_of_mem hx2.1, hc]
  have k1 := p386_tri_mid n (S.erase x1) e1 hx1.2 x2 x3 x4
    (Finset.mem_erase.mpr ⟨h12.symm, hx2.1⟩) (Finset.mem_erase.mpr ⟨m3.2.1, m3.2.2⟩)
    (Finset.mem_erase.mpr ⟨m4.2.1, m4.2.2⟩) m3.1.symm m4.1.symm h34
  have k2 := p386_tri_mid n (S.erase x2) e2 hx2.2 x1 x3 x4
    (Finset.mem_erase.mpr ⟨h12, hx1.1⟩) (Finset.mem_erase.mpr ⟨m3.1, m3.2.2⟩)
    (Finset.mem_erase.mpr ⟨m4.1, m4.2.2⟩) m3.2.1.symm m4.2.1.symm h34
  have hS : ∀ z, z ∈ S ↔ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 := by
    intro z
    constructor
    · intro hz
      by_cases z1 : z = x1
      · exact Or.inl z1
      by_cases z2 : z = x2
      · exact Or.inr (Or.inl z2)
      have hz' : z ∈ (S.erase x1).erase x2 :=
        Finset.mem_erase.mpr ⟨z2, Finset.mem_erase.mpr ⟨z1, hz⟩⟩
      rw [hE, Finset.mem_insert, Finset.mem_singleton] at hz'
      exact Or.inr (Or.inr hz')
    · rintro (h | h | h | h)
      · rw [h]
        exact hx1.1
      · rw [h]
        exact hx2.1
      · rw [h]
        exact m3.2.2
      · rw [h]
        exact m4.2.2
  have d34 : ¬ (x3.1.val = x4.1.val ∧ x3.2.val = x4.2.val) :=
    fun h => h34 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have hl := p386_ar_line2 x1.2.val x2.2.val x3.2.val x4.2.val x1.1.val x2.1.val x3.1.val
    x4.1.val k1 k2 d34
  have d12 : ¬ (x1.1.val = x2.1.val ∧ x1.2.val = x2.2.val) :=
    fun h => h12 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have d13 : ¬ (x1.1.val = x3.1.val ∧ x1.2.val = x3.2.val) :=
    fun h => m3.2.1 (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
  have d14 : ¬ (x1.1.val = x4.1.val ∧ x1.2.val = x4.2.val) :=
    fun h => m4.2.1 (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
  have d23 : ¬ (x2.1.val = x3.1.val ∧ x2.2.val = x3.2.val) :=
    fun h => m3.1 (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
  have d24 : ¬ (x2.1.val = x4.1.val ∧ x2.2.val = x4.2.val) :=
    fun h => m4.1 (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
  exact ⟨x1, x2, x3, x4, hS, d12, d13, d14, d23, d24, d34, hl⟩

theorem p386_quad_lineC (n : ℕ) (S : Finset (Fin n × Fin n)) (x1 x2 x3 x4 : Fin n × Fin n) :
    (∀ z, z ∈ S ↔ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4) →
    ¬ (x1.1.val = x2.1.val ∧ x1.2.val = x2.2.val) → ¬ (x1.1.val = x3.1.val ∧ x1.2.val = x3.2.val) →
    ¬ (x1.1.val = x4.1.val ∧ x1.2.val = x4.2.val) → ¬ (x2.1.val = x3.1.val ∧ x2.2.val = x3.2.val) →
    ¬ (x2.1.val = x4.1.val ∧ x2.2.val = x4.2.val) → ¬ (x3.1.val = x4.1.val ∧ x3.2.val = x4.2.val) →
    x1.2.val = x3.2.val → x2.2.val = x3.2.val → x3.2.val = x4.2.val →
    ∃ j a b c d : ℕ, j < n ∧ a < b ∧ b < c ∧ c < d ∧ d < n ∧ S = p386_quadC n j a b c d := by
  intro hS d12 d13 d14 d23 d24 d34 a1 a2 a3
  have b1 := x1.1.isLt
  have b2 := x2.1.isLt
  have b3 := x3.1.isLt
  have b4 := x4.1.isLt
  obtain ⟨a, b, c, d, hab, hbc, hcd, hsort⟩ := p386_sort4 x1.1.val x2.1.val x3.1.val x4.1.val
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := (hsort d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  clear d12 d13 d14 d23 d24 d34
  refine ⟨x1.2.val, a, b, c, d, x1.2.isLt, hab, hbc, hcd, by omega, ?_⟩
  ext z
  rw [hS, p386_mem_quadC]
  have hz := hsort z.1.val
  simp only [Prod.ext_iff, Fin.ext_iff]
  omega

theorem p386_quad_lineR (n : ℕ) (S : Finset (Fin n × Fin n)) (x1 x2 x3 x4 : Fin n × Fin n) :
    (∀ z, z ∈ S ↔ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4) →
    ¬ (x1.1.val = x2.1.val ∧ x1.2.val = x2.2.val) → ¬ (x1.1.val = x3.1.val ∧ x1.2.val = x3.2.val) →
    ¬ (x1.1.val = x4.1.val ∧ x1.2.val = x4.2.val) → ¬ (x2.1.val = x3.1.val ∧ x2.2.val = x3.2.val) →
    ¬ (x2.1.val = x4.1.val ∧ x2.2.val = x4.2.val) → ¬ (x3.1.val = x4.1.val ∧ x3.2.val = x4.2.val) →
    x1.1.val = x3.1.val → x2.1.val = x3.1.val → x3.1.val = x4.1.val →
    ∃ j a b c d : ℕ, j < n ∧ a < b ∧ b < c ∧ c < d ∧ d < n ∧ S = p386_quadR n j a b c d := by
  intro hS d12 d13 d14 d23 d24 d34 a1 a2 a3
  have b1 := x1.2.isLt
  have b2 := x2.2.isLt
  have b3 := x3.2.isLt
  have b4 := x4.2.isLt
  obtain ⟨a, b, c, d, hab, hbc, hcd, hsort⟩ := p386_sort4 x1.2.val x2.2.val x3.2.val x4.2.val
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := (hsort d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  clear d12 d13 d14 d23 d24 d34
  refine ⟨x1.1.val, a, b, c, d, x1.1.isLt, hab, hbc, hcd, by omega, ?_⟩
  ext z
  rw [hS, p386_mem_quadR]
  have hz := hsort z.2.val
  simp only [Prod.ext_iff, Fin.ext_iff]
  omega

/-- A 4-set with two removable points consists of four points of one column or one row. -/
theorem p386_quad_struct (n : ℕ) (S : Finset (Fin n × Fin n)) (hc : S.card = 4)
    (h2 : p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2) :
    ∃ j a b c d : ℕ, j < n ∧ a < b ∧ b < c ∧ c < d ∧ d < n ∧
      (S = p386_quadC n j a b c d ∨ S = p386_quadR n j a b c d) := by
  obtain ⟨x1, x2, x3, x4, hS, d12, d13, d14, d23, d24, d34, hl⟩ := p386_quad_pts n S hc h2
  rcases hl with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · obtain ⟨j, a, b, c, d, g1, g2, g3, g4, g5, g6⟩ :=
      p386_quad_lineC n S x1 x2 x3 x4 hS d12 d13 d14 d23 d24 d34 a1 a2 a3
    exact ⟨j, a, b, c, d, g1, g2, g3, g4, g5, Or.inl g6⟩
  · obtain ⟨j, a, b, c, d, g1, g2, g3, g4, g5, g6⟩ :=
      p386_quad_lineR n S x1 x2 x3 x4 hS d12 d13 d14 d23 d24 d34 a1 a2 a3
    exact ⟨j, a, b, c, d, g1, g2, g3, g4, g5, Or.inr g6⟩

/-- The increasing position quadruples below `n` with one of the three patterns. -/
def p386_T (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter fun x =>
    x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
    (x.1 + x.2.2.1 = 2 * x.2.1 ∧ x.2.1 + x.2.2.2 = 2 * x.2.2.1 ∨ x.2.1 + x.2.2.2 = 2 * x.2.2.1 ∧ x.1 + x.2.2.2 = 2 * x.2.1 ∨
      x.1 + x.2.2.1 = 2 * x.2.1 ∧ x.1 + x.2.2.2 = 2 * x.2.2.1)

theorem p386_mem_T (n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : x ∈ p386_T n ↔
    (x.1 < n ∧ x.2.1 < n ∧ x.2.2.1 < n ∧ x.2.2.2 < n) ∧
    x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
    (x.1 + x.2.2.1 = 2 * x.2.1 ∧ x.2.1 + x.2.2.2 = 2 * x.2.2.1 ∨ x.2.1 + x.2.2.2 = 2 * x.2.2.1 ∧ x.1 + x.2.2.2 = 2 * x.2.1 ∨
      x.1 + x.2.2.1 = 2 * x.2.1 ∧ x.1 + x.2.2.2 = 2 * x.2.2.1) := by
  unfold p386_T
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]

theorem p386_T_eq (n : ℕ) : p386_T n =
    ((p386_I 3 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1))) ∪
    (p386_I 4 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1), x.2 + 4 * (x.1 + 1)))) ∪
    (p386_I 4 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 4 * (x.1 + 1))) := by
  ext x
  constructor
  · intro hx
    rw [p386_mem_T] at hx
    obtain ⟨hb, h1, h2, h3, hp⟩ := hx
    rcases hp with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(x.2.1 - x.1 - 1, x.1), ?_, ?_⟩))))
      · rw [p386_mem_I]
        dsimp only
        omega
      · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(x.2.2.2 - x.2.2.1 - 1, x.1), ?_, ?_⟩))))
      · rw [p386_mem_I]
        dsimp only
        omega
      · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨(x.2.1 - x.1 - 1, x.1), ?_, ?_⟩))
      · rw [p386_mem_I]
        dsimp only
        omega
      · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  · intro hx
    rw [Finset.mem_union, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [p386_mem_I] at hy
      rw [p386_mem_T]
      dsimp only
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [p386_mem_I] at hy
      rw [p386_mem_T]
      dsimp only
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [p386_mem_I] at hy
      rw [p386_mem_T]
      dsimp only
      omega

theorem p386_T_card (n : ℕ) : (p386_T n).card =
    (∑ h ∈ Finset.range n, (n - 3 * (h + 1))) + 2 * ∑ h ∈ Finset.range n, (n - 4 * (h + 1)) := by
  have i1 : Set.InjOn (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1)))
      ((p386_I 3 n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro y _ y' _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  have i2 : Set.InjOn (fun x : ℕ × ℕ => (x.2, x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1), x.2 + 4 * (x.1 + 1)))
      ((p386_I 4 n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro y _ y' _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  have i3 : Set.InjOn (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 4 * (x.1 + 1)))
      ((p386_I 4 n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro y _ y' _ he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  have d1 : Disjoint ((p386_I 3 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1))))
      ((p386_I 4 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1), x.2 + 4 * (x.1 + 1)))) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y', _, he⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at he
    omega
  have d2 : Disjoint ((p386_I 3 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1))))
      ((p386_I 4 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 4 * (x.1 + 1)))) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y', _, he⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at he
    omega
  have d3 : Disjoint ((p386_I 4 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + 2 * (x.1 + 1), x.2 + 3 * (x.1 + 1), x.2 + 4 * (x.1 + 1))))
      ((p386_I 4 n).image
      (fun x : ℕ × ℕ => (x.2, x.2 + (x.1 + 1), x.2 + 2 * (x.1 + 1), x.2 + 4 * (x.1 + 1)))) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y', _, he⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at he
    omega
  rw [p386_T_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d2, d3⟩),
    Finset.card_union_of_disjoint d1, Finset.card_image_of_injOn i1,
    Finset.card_image_of_injOn i2, Finset.card_image_of_injOn i3, p386_I_card, p386_I_card]
  omega

/-- (g4u) The number of 4-sets of the grid with exactly two removable points. -/
theorem p386_g4u (n : ℕ) :
    (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter fun S =>
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2).card =
      2 * n * ((∑ h ∈ Finset.range n, (n - 3 * (h + 1))) + 2 * ∑ h ∈ Finset.range n, (n - 4 * (h + 1))) := by
  have e : (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 4).filter fun S =>
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2) =
      (Finset.range n ×ˢ p386_T n).image (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        p386_quadC n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∪
      (Finset.range n ×ˢ p386_T n).image (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        p386_quadR n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hc⟩, h2⟩
      obtain ⟨j, a, b, c, d, hj, hab, hbc, hcd, hd, hS⟩ := p386_quad_struct n S hc h2
      rcases hS with hS | hS
      · refine Or.inl ⟨(j, (a, b, c, d)), ?_, hS.symm⟩
        rw [hS] at h2
        have hp := (p386_quadC_c n j a b c d hj hab hbc hcd hd).mp h2
        rw [Finset.mem_product, Finset.mem_range, p386_mem_T]
        dsimp only
        exact ⟨hj, ⟨by omega, by omega, by omega, hd⟩, hab, hbc, hcd, hp⟩
      · refine Or.inr ⟨(j, (a, b, c, d)), ?_, hS.symm⟩
        rw [hS] at h2
        have hp := (p386_quadR_c n j a b c d hj hab hbc hcd hd).mp h2
        rw [Finset.mem_product, Finset.mem_range, p386_mem_T]
        dsimp only
        exact ⟨hj, ⟨by omega, by omega, by omega, hd⟩, hab, hbc, hcd, hp⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rw [Finset.mem_product, Finset.mem_range, p386_mem_T] at hx
        obtain ⟨hj, ⟨_, _, _, hd⟩, hab, hbc, hcd, hp⟩ := hx
        exact ⟨⟨Finset.subset_univ _, p386_quadC_card n _ _ _ _ _ hj hab hbc hcd hd⟩,
          (p386_quadC_c n _ _ _ _ _ hj hab hbc hcd hd).mpr hp⟩
      · rw [Finset.mem_product, Finset.mem_range, p386_mem_T] at hx
        obtain ⟨hj, ⟨_, _, _, hd⟩, hab, hbc, hcd, hp⟩ := hx
        exact ⟨⟨Finset.subset_univ _, p386_quadR_card n _ _ _ _ _ hj hab hbc hcd hd⟩,
          (p386_quadR_c n _ _ _ _ _ hj hab hbc hcd hd).mpr hp⟩
  have iC : Set.InjOn (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        p386_quadC n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      ((Finset.range n ×ˢ p386_T n : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, p386_mem_T] at hx hy
    have h1 := p386_quadC_inj n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1
      y.2.2.2.2 hx.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.1.2.2.2 hy.2.2.1 hy.2.2.2.1
      hy.2.2.2.2.1 hxy
    exact Prod.ext h1.1 (Prod.ext h1.2.1 (Prod.ext h1.2.2.1 (Prod.ext h1.2.2.2.1 h1.2.2.2.2)))
  have iR : Set.InjOn (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        p386_quadR n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      ((Finset.range n ×ˢ p386_T n : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ × ℕ × ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, p386_mem_T] at hx hy
    have h1 := p386_quadR_inj n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1
      y.2.2.2.2 hx.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.1.2.2.2 hy.2.2.1 hy.2.2.2.1
      hy.2.2.2.2.1 hxy
    exact Prod.ext h1.1 (Prod.ext h1.2.1 (Prod.ext h1.2.2.1 (Prod.ext h1.2.2.2.1 h1.2.2.2.2)))
  have dj : Disjoint ((Finset.range n ×ˢ p386_T n).image (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        p386_quadC n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      ((Finset.range n ×ˢ p386_T n).image (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        p386_quadR n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) := by
    rw [Finset.disjoint_left]
    intro t h1' h2'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2'
    rw [Finset.mem_product, Finset.mem_range, p386_mem_T] at hx
    exact p386_quadC_ne_quadR n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1
      y.2.2.2.2 hx.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.1.2.2.2 hy.symm
  rw [e, Finset.card_union_of_disjoint dj, Finset.card_image_of_injOn iC,
    Finset.card_image_of_injOn iR, Finset.card_product, Finset.card_range, p386_T_card]
  ring

/-- (g4m) The number of 4-subsets of the middle row with exactly two removable points. -/
theorem p386_g4m (n : ℕ) (ho : n % 2 = 1) :
    (((p386_mid n).powersetCard 4).filter fun S =>
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2).card =
      (∑ h ∈ Finset.range n, (n - 3 * (h + 1))) + 2 * ∑ h ∈ Finset.range n, (n - 4 * (h + 1)) := by
  have hjn : n / 2 < n := by omega
  have e : (((p386_mid n).powersetCard 4).filter fun S =>
      p386_c (fun t : Finset (Fin n × Fin n) => ¬ OMA.S_oeis_a296999.Admissible t) S = 2) =
      (p386_T n).image (fun x : ℕ × ℕ × ℕ × ℕ =>
        p386_quadR n (n / 2) x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hc⟩, h2⟩
      obtain ⟨j, a, b, c, d, hj, hab, hbc, hcd, hd, hS⟩ := p386_quad_struct n S hc h2
      rcases hS with hS | hS
      · exfalso
        obtain ⟨e1, e2, e3, e4, he, _, h1, h2', _, _⟩ :=
          p386_quadC_elts n j a b c d hj hab hbc hcd hd
        have m1 : e1 ∈ p386_mid n := hsub (by
          rw [hS, he]
          exact Finset.mem_insert_self _ _)
        have m2 : e2 ∈ p386_mid n := hsub (by
          rw [hS, he]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        unfold p386_mid at m1 m2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
        omega
      · obtain ⟨e1, e2, e3, e4, he, ⟨g1, _, _, _⟩, h1, _, _, _⟩ :=
          p386_quadR_elts n j a b c d hj hab hbc hcd hd
        have m1 : e1 ∈ p386_mid n := hsub (by
          rw [hS, he]
          exact Finset.mem_insert_self _ _)
        unfold p386_mid at m1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1
        have hj' : j = n / 2 := by omega
        rw [hS] at h2
        have hp := (p386_quadR_c n j a b c d hj hab hbc hcd hd).mp h2
        refine ⟨(a, b, c, d), ?_, ?_⟩
        · rw [p386_mem_T]
          dsimp only
          exact ⟨⟨by omega, by omega, by omega, hd⟩, hab, hbc, hcd, hp⟩
        · show p386_quadR n (n / 2) a b c d = S
          rw [hS, hj']
    · rintro ⟨x, hx, rfl⟩
      rw [p386_mem_T] at hx
      obtain ⟨⟨_, _, _, hd⟩, hab, hbc, hcd, hp⟩ := hx
      refine ⟨⟨?_, p386_quadR_card n _ _ _ _ _ hjn hab hbc hcd hd⟩,
        (p386_quadR_c n _ _ _ _ _ hjn hab hbc hcd hd).mpr hp⟩
      intro z hz
      rw [p386_mem_quadR] at hz
      unfold p386_mid
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have i1 : Set.InjOn (fun x : ℕ × ℕ × ℕ × ℕ =>
        p386_quadR n (n / 2) x.1 x.2.1 x.2.2.1 x.2.2.2)
      ((p386_T n : Finset (ℕ × ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ × ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, p386_mem_T] at hx hy
    have h1 := p386_quadR_inj n (n / 2) x.1 x.2.1 x.2.2.1 x.2.2.2 (n / 2) y.1 y.2.1 y.2.2.1
      y.2.2.2 hjn hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.1.2.2.2 hy.2.1 hy.2.2.1 hy.2.2.2.1 hxy
    exact Prod.ext h1.2.1 (Prod.ext h1.2.2.1 (Prod.ext h1.2.2.2.1 h1.2.2.2.2))
  rw [e, Finset.card_image_of_injOn i1, p386_T_card]

/-! ### Glue: from the fixed-set counts to `a n = p386_cf n` -/

/-- The statement of the five fixed-set counts (modules M3-M7): identity, quarter turn, half turn,
transposition, axis reflection. -/
def p386_Counts (n : ℕ) : Prop :=
  p386_Hyp n (p386_fix n 0) (p386_fix n 1) (p386_fix n 2) (p386_fix n 4) (p386_fix n 5)
    (p386_fix n 5)

theorem p386_bridge (n : ℕ) (hc : p386_Counts n) : OMA.S_oeis_a296999.a n = p386_cf n := by
  have hB := p386_burnside_a n
  rw [Fin.sum_univ_eight, p386_fix_3, p386_fix_6, p386_fix_7] at hB
  have hA := p386_assembly n _ _ _ _ _ _ hc
  rw [p386_a_eq]
  have hBq := congrArg (Nat.cast : ℕ → ℚ) hB
  push_cast at hBq
  linarith

/-- The fixed-set counts follow from the two counts that are proved last: the identity (C0) and the
non-admissible 4-subsets of the middle row for odd `n` (R2). -/
theorem p386_counts_of
    (h0 : ∀ n : ℕ, p386_fix n 0 + 2 * n * p386_S 2 n * (n * n) =
      (n * n).choose 4 + 2 * n * (p386_S 3 n + 2 * p386_S 4 n) + 6 * n * p386_S 2 n)
    (hR : ∀ n : ℕ, n % 2 = 1 → ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 4 0).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card + (p386_S 3 n + 2 * p386_S 4 n) +
        3 * p386_S 2 n = p386_S 2 n * n) :
    ∀ n : ℕ, p386_Counts n := by
  intro n
  have hA : p386_Axis n (p386_fix n 5) := by
    unfold p386_Axis
    exact ⟨fun he => p386_C5_even n he, fun ho => p386_C5_odd_of n ho _ _ (hR n ho)⟩
  unfold p386_Counts p386_Hyp
  exact ⟨h0 n, p386_C1 n, p386_C2 n, p386_C4 n, hA, hA⟩

theorem p386_S2_small (n : ℕ) (h : n < 3) : p386_S 2 n = 0 := by
  unfold p386_S
  exact Finset.sum_eq_zero (fun k hk => by rw [Finset.mem_range] at hk; omega)

/-- (C0) The number of admissible 4-sets. -/
theorem p386_C0 (n : ℕ) : p386_fix n 0 + 2 * n * p386_S 2 n * (n * n) =
      (n * n).choose 4 + 2 * n * (p386_S 3 n + 2 * p386_S 4 n) + 6 * n * p386_S 2 n :=
  p386_C0_of n (p386_S 2 n) (p386_S 3 n + 2 * p386_S 4 n)
    (fun S hS => p386_g2 n S (Finset.mem_powersetCard.mp hS).2) (p386_g3u n) (p386_g4u n)
    (p386_S2_small n)

/-- (R2) The non-admissible 4-subsets of the middle row, `n` odd. -/
theorem p386_R2 (n : ℕ) (ho : n % 2 = 1) : ((p386_J (p386_act n 5) (p386_mid n) (p386_low n) 4 0).filter
      fun S => ¬ OMA.S_oeis_a296999.Admissible S).card + (p386_S 3 n + 2 * p386_S 4 n) +
        3 * p386_S 2 n = p386_S 2 n * n :=
  p386_R2_of n ho (p386_S 2 n) (p386_S 3 n + 2 * p386_S 4 n)
    (fun S hS => p386_g2 n S (Finset.mem_powersetCard.mp hS).2) (p386_g3m n ho) (p386_g4m n ho)
    (p386_S2_small n)

end OeisA296999Corrected

open OMA.S_oeis_a296999 OeisA296999Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a296999.main := by
  have ha : a = p386_cf :=
    funext fun n => p386_bridge n (p386_counts_of p386_C0 p386_R2 n)
  rw [ha]
  exact p386_main_cf
