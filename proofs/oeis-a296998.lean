import OMAStatements.S_oeis_a296998

import Mathlib

/-!
# OEIS A296998: Barker's recurrence (in the integers), with a closed form for the sequence

`a(n)` is the number of 4-subsets of the `n × n` grid without three points in arithmetic
progression on a row or a column.

Closed form.  Let `S k n = ∑_{y < n} ⌊y / k⌋`, the number of pairs `(x, d)` with `d ≥ 1` and
`x + k d < n`.  Then

  `a(n) = C(n², 4) - 2 n S 2 n (n² - 3) + 2 n (S 3 n + 2 S 4 n)`.

Proof of the closed form (lemma `count`).  The progressions on a row or a column (`Bad3`) are
the images of `2 n S 2 n` parameters.  Counting the pairs (progression `t`, 4-set `s ⊇ t`) in
two ways gives `∑_s k(s) = |Bad3| (n² - 3)`, where `k(s)` is the number of progressions inside
`s`.  Two different progressions inside a 4-set share two points, so they lie on one line and
their union is `{x, x+g, x+2g, x+3g}`, `{x, x+g, x+2g, x+4g}` or `{x, x+2g, x+3g, x+4g}`
(`two_T`); each such 4-set (`TwoAP`, `2 n (S 3 n + 2 S 4 n)` of them) contains exactly two
progressions (`K_of_twoAP`).  Hence `k(s) = [s is bad] + [s ∈ TwoAP]`, and the number of bad
4-sets is `|Bad3| (n² - 3) - |TwoAP|`.

Recurrence (lemma `F_rec`).  `4 S 2 n = n² - 2n + e₂(n)`, `6 S 3 n = n² - 3n + b₃(n)`,
`8 S 4 n = n² - 4n + g₄(n)` with `e₂, b₃, g₄` of periods 2, 3, 4.  So `24 a(n)` is a polynomial
in `n` and these periodic terms, and the recurrence is a polynomial identity (`ring`), for
arbitrary values of the periodic terms.
-/

noncomputable section

open scoped Classical

namespace A296998Corrected
open OMA.S_oeis_a296998 Finset


/-- `S k n = ∑_{y < n} ⌊y / k⌋`: the number of pairs `(x, d)` with `d ≥ 1`, `x + k d < n`. -/
def S (k n : ℕ) : ℕ := ∑ y ∈ Finset.range n, y / k
def e2 (n : ℕ) : ℤ := ((n % 2 : ℕ) : ℤ)
def b3 (n : ℕ) : ℤ := if n % 3 = 0 then 0 else 2
def g4 (n : ℕ) : ℤ := if n % 4 = 0 then 0 else if n % 4 = 2 then 4 else 3

lemma S_succ (k n : ℕ) : S k (n + 1) = S k n + n / k := by
  unfold S
  rw [Finset.sum_range_succ]

lemma S2c (n : ℕ) : 4 * (S 2 n : ℤ) = (n : ℤ) ^ 2 - 2 * n + e2 n := by
  induction n with
  | zero => simp [S, e2]
  | succ n ih =>
    have hq : ((n : ℤ) + 1) ^ 2 = (n : ℤ) ^ 2 + 2 * n + 1 := by ring
    rw [S_succ]
    unfold e2 at *
    push_cast at *
    rw [hq]
    generalize (n : ℤ) ^ 2 = q at *
    omega

lemma S3c (n : ℕ) : 6 * (S 3 n : ℤ) = (n : ℤ) ^ 2 - 3 * n + b3 n := by
  induction n with
  | zero => simp [S, b3]
  | succ n ih =>
    have hq : ((n : ℤ) + 1) ^ 2 = (n : ℤ) ^ 2 + 2 * n + 1 := by ring
    rw [S_succ]
    unfold b3 at *
    push_cast at *
    rw [hq]
    generalize (n : ℤ) ^ 2 = q at *
    split_ifs at * <;> omega

lemma S4c (n : ℕ) : 8 * (S 4 n : ℤ) = (n : ℤ) ^ 2 - 4 * n + g4 n := by
  induction n with
  | zero => simp [S, g4]
  | succ n ih =>
    have hq : ((n : ℤ) + 1) ^ 2 = (n : ℤ) ^ 2 + 2 * n + 1 := by ring
    rw [S_succ]
    unfold g4 at *
    push_cast at *
    rw [hq]
    generalize (n : ℤ) ^ 2 = q at *
    split_ifs at * <;> omega

lemma choose2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linear_combination ih

lemma choose3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = N * (N - 1) * (N - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.choose_succ_succ']
    push_cast
    linear_combination ih + 3 * choose2 N

lemma choose4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = N * (N - 1) * (N - 2) * (N - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.choose_succ_succ']
    push_cast
    linear_combination ih + 4 * choose3 N

/-- The closed form of the count. -/
def F (n : ℕ) : ℤ :=
  ((n ^ 2).choose 4 : ℤ) - 2 * n * S 2 n * ((n : ℤ) ^ 2 - 3) + 2 * n * (S 3 n + 2 * S 4 n)

lemma F24 (n : ℕ) : 24 * F n =
    (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) * ((n : ℤ) ^ 2 - 2) * ((n : ℤ) ^ 2 - 3)
      - 12 * n * ((n : ℤ) ^ 2 - 3) * ((n : ℤ) ^ 2 - 2 * n + e2 n)
      + 8 * n * ((n : ℤ) ^ 2 - 3 * n + b3 n) + 12 * n * ((n : ℤ) ^ 2 - 4 * n + g4 n) := by
  unfold F
  have h := choose4 (n ^ 2)
  push_cast at h
  linear_combination h - 12 * n * ((n : ℤ) ^ 2 - 3) * S2c n + 8 * n * S3c n + 12 * n * S4c n

/-- Barker's recurrence for the closed form. -/
theorem F_rec (m : ℕ) : F (m + 21) =
    3 * F (m + 20) - F (m + 19) - 3 * F (m + 18) + F (m + 17) - 3 * F (m + 16) + 8 * F (m + 15) - 2 * F (m + 13) - 2 * F (m + 12) - 10 * F (m + 11) + 10 * F (m + 10) + 2 * F (m + 9) + 2 * F (m + 8) - 8 * F (m + 6) + 3 * F (m + 5) - F (m + 4) + 3 * F (m + 3) + F (m + 2) - 3 * F (m + 1) + F m := by
  have E2 : e2 (m + 2) = e2 (m) := by
    unfold e2; rw [show (m + 2) % 2 = (m) % 2 by omega]
  have E3 : e2 (m + 3) = e2 (m + 1) := by
    unfold e2; rw [show (m + 3) % 2 = ((m + 1)) % 2 by omega]
  have E4 : e2 (m + 4) = e2 (m) := by
    unfold e2; rw [show (m + 4) % 2 = (m) % 2 by omega]
  have E5 : e2 (m + 5) = e2 (m + 1) := by
    unfold e2; rw [show (m + 5) % 2 = ((m + 1)) % 2 by omega]
  have E6 : e2 (m + 6) = e2 (m) := by
    unfold e2; rw [show (m + 6) % 2 = (m) % 2 by omega]
  have E7 : e2 (m + 7) = e2 (m + 1) := by
    unfold e2; rw [show (m + 7) % 2 = ((m + 1)) % 2 by omega]
  have E8 : e2 (m + 8) = e2 (m) := by
    unfold e2; rw [show (m + 8) % 2 = (m) % 2 by omega]
  have E9 : e2 (m + 9) = e2 (m + 1) := by
    unfold e2; rw [show (m + 9) % 2 = ((m + 1)) % 2 by omega]
  have E10 : e2 (m + 10) = e2 (m) := by
    unfold e2; rw [show (m + 10) % 2 = (m) % 2 by omega]
  have E11 : e2 (m + 11) = e2 (m + 1) := by
    unfold e2; rw [show (m + 11) % 2 = ((m + 1)) % 2 by omega]
  have E12 : e2 (m + 12) = e2 (m) := by
    unfold e2; rw [show (m + 12) % 2 = (m) % 2 by omega]
  have E13 : e2 (m + 13) = e2 (m + 1) := by
    unfold e2; rw [show (m + 13) % 2 = ((m + 1)) % 2 by omega]
  have E14 : e2 (m + 14) = e2 (m) := by
    unfold e2; rw [show (m + 14) % 2 = (m) % 2 by omega]
  have E15 : e2 (m + 15) = e2 (m + 1) := by
    unfold e2; rw [show (m + 15) % 2 = ((m + 1)) % 2 by omega]
  have E16 : e2 (m + 16) = e2 (m) := by
    unfold e2; rw [show (m + 16) % 2 = (m) % 2 by omega]
  have E17 : e2 (m + 17) = e2 (m + 1) := by
    unfold e2; rw [show (m + 17) % 2 = ((m + 1)) % 2 by omega]
  have E18 : e2 (m + 18) = e2 (m) := by
    unfold e2; rw [show (m + 18) % 2 = (m) % 2 by omega]
  have E19 : e2 (m + 19) = e2 (m + 1) := by
    unfold e2; rw [show (m + 19) % 2 = ((m + 1)) % 2 by omega]
  have E20 : e2 (m + 20) = e2 (m) := by
    unfold e2; rw [show (m + 20) % 2 = (m) % 2 by omega]
  have E21 : e2 (m + 21) = e2 (m + 1) := by
    unfold e2; rw [show (m + 21) % 2 = ((m + 1)) % 2 by omega]
  have B3 : b3 (m + 3) = b3 (m) := by
    unfold b3; rw [show (m + 3) % 3 = (m) % 3 by omega]
  have B4 : b3 (m + 4) = b3 (m + 1) := by
    unfold b3; rw [show (m + 4) % 3 = (m + 1) % 3 by omega]
  have B5 : b3 (m + 5) = b3 (m + 2) := by
    unfold b3; rw [show (m + 5) % 3 = (m + 2) % 3 by omega]
  have B6 : b3 (m + 6) = b3 (m) := by
    unfold b3; rw [show (m + 6) % 3 = (m) % 3 by omega]
  have B7 : b3 (m + 7) = b3 (m + 1) := by
    unfold b3; rw [show (m + 7) % 3 = (m + 1) % 3 by omega]
  have B8 : b3 (m + 8) = b3 (m + 2) := by
    unfold b3; rw [show (m + 8) % 3 = (m + 2) % 3 by omega]
  have B9 : b3 (m + 9) = b3 (m) := by
    unfold b3; rw [show (m + 9) % 3 = (m) % 3 by omega]
  have B10 : b3 (m + 10) = b3 (m + 1) := by
    unfold b3; rw [show (m + 10) % 3 = (m + 1) % 3 by omega]
  have B11 : b3 (m + 11) = b3 (m + 2) := by
    unfold b3; rw [show (m + 11) % 3 = (m + 2) % 3 by omega]
  have B12 : b3 (m + 12) = b3 (m) := by
    unfold b3; rw [show (m + 12) % 3 = (m) % 3 by omega]
  have B13 : b3 (m + 13) = b3 (m + 1) := by
    unfold b3; rw [show (m + 13) % 3 = (m + 1) % 3 by omega]
  have B14 : b3 (m + 14) = b3 (m + 2) := by
    unfold b3; rw [show (m + 14) % 3 = (m + 2) % 3 by omega]
  have B15 : b3 (m + 15) = b3 (m) := by
    unfold b3; rw [show (m + 15) % 3 = (m) % 3 by omega]
  have B16 : b3 (m + 16) = b3 (m + 1) := by
    unfold b3; rw [show (m + 16) % 3 = (m + 1) % 3 by omega]
  have B17 : b3 (m + 17) = b3 (m + 2) := by
    unfold b3; rw [show (m + 17) % 3 = (m + 2) % 3 by omega]
  have B18 : b3 (m + 18) = b3 (m) := by
    unfold b3; rw [show (m + 18) % 3 = (m) % 3 by omega]
  have B19 : b3 (m + 19) = b3 (m + 1) := by
    unfold b3; rw [show (m + 19) % 3 = (m + 1) % 3 by omega]
  have B20 : b3 (m + 20) = b3 (m + 2) := by
    unfold b3; rw [show (m + 20) % 3 = (m + 2) % 3 by omega]
  have B21 : b3 (m + 21) = b3 (m) := by
    unfold b3; rw [show (m + 21) % 3 = (m) % 3 by omega]
  have G4 : g4 (m + 4) = g4 (m) := by
    unfold g4; rw [show (m + 4) % 4 = (m) % 4 by omega]
  have G5 : g4 (m + 5) = g4 (m + 1) := by
    unfold g4; rw [show (m + 5) % 4 = (m + 1) % 4 by omega]
  have G6 : g4 (m + 6) = g4 (m + 2) := by
    unfold g4; rw [show (m + 6) % 4 = (m + 2) % 4 by omega]
  have G7 : g4 (m + 7) = g4 (m + 3) := by
    unfold g4; rw [show (m + 7) % 4 = (m + 3) % 4 by omega]
  have G8 : g4 (m + 8) = g4 (m) := by
    unfold g4; rw [show (m + 8) % 4 = (m) % 4 by omega]
  have G9 : g4 (m + 9) = g4 (m + 1) := by
    unfold g4; rw [show (m + 9) % 4 = (m + 1) % 4 by omega]
  have G10 : g4 (m + 10) = g4 (m + 2) := by
    unfold g4; rw [show (m + 10) % 4 = (m + 2) % 4 by omega]
  have G11 : g4 (m + 11) = g4 (m + 3) := by
    unfold g4; rw [show (m + 11) % 4 = (m + 3) % 4 by omega]
  have G12 : g4 (m + 12) = g4 (m) := by
    unfold g4; rw [show (m + 12) % 4 = (m) % 4 by omega]
  have G13 : g4 (m + 13) = g4 (m + 1) := by
    unfold g4; rw [show (m + 13) % 4 = (m + 1) % 4 by omega]
  have G14 : g4 (m + 14) = g4 (m + 2) := by
    unfold g4; rw [show (m + 14) % 4 = (m + 2) % 4 by omega]
  have G15 : g4 (m + 15) = g4 (m + 3) := by
    unfold g4; rw [show (m + 15) % 4 = (m + 3) % 4 by omega]
  have G16 : g4 (m + 16) = g4 (m) := by
    unfold g4; rw [show (m + 16) % 4 = (m) % 4 by omega]
  have G17 : g4 (m + 17) = g4 (m + 1) := by
    unfold g4; rw [show (m + 17) % 4 = (m + 1) % 4 by omega]
  have G18 : g4 (m + 18) = g4 (m + 2) := by
    unfold g4; rw [show (m + 18) % 4 = (m + 2) % 4 by omega]
  have G19 : g4 (m + 19) = g4 (m + 3) := by
    unfold g4; rw [show (m + 19) % 4 = (m + 3) % 4 by omega]
  have G20 : g4 (m + 20) = g4 (m) := by
    unfold g4; rw [show (m + 20) % 4 = (m) % 4 by omega]
  have G21 : g4 (m + 21) = g4 (m + 1) := by
    unfold g4; rw [show (m + 21) % 4 = (m + 1) % 4 by omega]
  have h21 := F24 (m + 21)
  rw [E21, B21, G21] at h21
  push_cast at h21
  have h20 := F24 (m + 20)
  rw [E20, B20, G20] at h20
  push_cast at h20
  have h19 := F24 (m + 19)
  rw [E19, B19, G19] at h19
  push_cast at h19
  have h18 := F24 (m + 18)
  rw [E18, B18, G18] at h18
  push_cast at h18
  have h17 := F24 (m + 17)
  rw [E17, B17, G17] at h17
  push_cast at h17
  have h16 := F24 (m + 16)
  rw [E16, B16, G16] at h16
  push_cast at h16
  have h15 := F24 (m + 15)
  rw [E15, B15, G15] at h15
  push_cast at h15
  have h13 := F24 (m + 13)
  rw [E13, B13, G13] at h13
  push_cast at h13
  have h12 := F24 (m + 12)
  rw [E12, B12, G12] at h12
  push_cast at h12
  have h11 := F24 (m + 11)
  rw [E11, B11, G11] at h11
  push_cast at h11
  have h10 := F24 (m + 10)
  rw [E10, B10, G10] at h10
  push_cast at h10
  have h9 := F24 (m + 9)
  rw [E9, B9, G9] at h9
  push_cast at h9
  have h8 := F24 (m + 8)
  rw [E8, B8, G8] at h8
  push_cast at h8
  have h6 := F24 (m + 6)
  rw [E6, B6, G6] at h6
  push_cast at h6
  have h5 := F24 (m + 5)
  rw [E5, B5, G5] at h5
  push_cast at h5
  have h4 := F24 (m + 4)
  rw [E4, B4, G4] at h4
  push_cast at h4
  have h3 := F24 (m + 3)
  rw [E3, B3] at h3
  push_cast at h3
  have h2 := F24 (m + 2)
  rw [E2] at h2
  push_cast at h2
  have h1 := F24 (m + 1)
  push_cast at h1
  have h0 := F24 m
  have key : 24 * (F (m + 21) - (3 * F (m + 20) - F (m + 19) - 3 * F (m + 18) + F (m + 17) - 3 * F (m + 16) + 8 * F (m + 15) - 2 * F (m + 13) - 2 * F (m + 12) - 10 * F (m + 11) + 10 * F (m + 10) + 2 * F (m + 9) + 2 * F (m + 8) - 8 * F (m + 6) + 3 * F (m + 5) - F (m + 4) + 3 * F (m + 3) + F (m + 2) - 3 * F (m + 1) + F m)) = 0 := by
    linear_combination h21 - 3 * h20 + h19 + 3 * h18 - h17 + 3 * h16 - 8 * h15 + 2 * h13 + 2 * h12 + 10 * h11 - 10 * h10 - 2 * h9 - 2 * h8 + 8 * h6 - 3 * h5 + h4 - 3 * h3 - h2 + 3 * h1 - h0
  omega



/-! ### One-dimensional sets -/

def T (x d : ℕ) : Finset ℕ := {x, x + d, x + 2 * d}
def QB (x g : ℕ) : Finset ℕ := {x, x + g, x + 2 * g, x + 3 * g}
def QC1 (x g : ℕ) : Finset ℕ := {x, x + g, x + 2 * g, x + 4 * g}
def QC2 (x g : ℕ) : Finset ℕ := {x, x + 2 * g, x + 3 * g, x + 4 * g}

lemma mem_T {w x d : ℕ} : w ∈ T x d ↔ w = x ∨ w = x + d ∨ w = x + 2 * d := by
  simp only [T, mem_insert, mem_singleton]
lemma mem_QB {w x g : ℕ} : w ∈ QB x g ↔ w = x ∨ w = x + g ∨ w = x + 2 * g ∨ w = x + 3 * g := by
  simp only [QB, mem_insert, mem_singleton]
lemma mem_QC1 {w x g : ℕ} : w ∈ QC1 x g ↔ w = x ∨ w = x + g ∨ w = x + 2 * g ∨ w = x + 4 * g := by
  simp only [QC1, mem_insert, mem_singleton]
lemma mem_QC2 {w x g : ℕ} :
    w ∈ QC2 x g ↔ w = x ∨ w = x + 2 * g ∨ w = x + 3 * g ∨ w = x + 4 * g := by
  simp only [QC2, mem_insert, mem_singleton]

lemma card_T (x d : ℕ) (hd : 1 ≤ d) : (T x d).card = 3 := by
  have h1 : x ∉ ({x + d, x + 2 * d} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h2 : x + d ∉ ({x + 2 * d} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  unfold T
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]

lemma card_QB (x g : ℕ) (hg : 1 ≤ g) : (QB x g).card = 4 := by
  have h1 : x ∉ ({x + g, x + 2 * g, x + 3 * g} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h2 : x + g ∉ ({x + 2 * g, x + 3 * g} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h3 : x + 2 * g ∉ ({x + 3 * g} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  unfold QB
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
    card_singleton]

lemma card_QC1 (x g : ℕ) (hg : 1 ≤ g) : (QC1 x g).card = 4 := by
  have h1 : x ∉ ({x + g, x + 2 * g, x + 4 * g} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h2 : x + g ∉ ({x + 2 * g, x + 4 * g} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h3 : x + 2 * g ∉ ({x + 4 * g} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  unfold QC1
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
    card_singleton]

lemma card_QC2 (x g : ℕ) (hg : 1 ≤ g) : (QC2 x g).card = 4 := by
  have h1 : x ∉ ({x + 2 * g, x + 3 * g, x + 4 * g} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h2 : x + 2 * g ∉ ({x + 3 * g, x + 4 * g} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h3 : x + 3 * g ∉ ({x + 4 * g} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  unfold QC2
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
    card_singleton]

lemma T_inj {x d y e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (h : T x d = T y e) : x = y ∧ d = e := by
  have h1 : x ∈ T y e := h ▸ mem_T.mpr (Or.inl rfl)
  have h2 : y ∈ T x d := h ▸ mem_T.mpr (Or.inl rfl)
  have h3 : x + 2 * d ∈ T y e := h ▸ mem_T.mpr (Or.inr (Or.inr rfl))
  have h4 : y + 2 * e ∈ T x d := h ▸ mem_T.mpr (Or.inr (Or.inr rfl))
  rw [mem_T] at h1 h2 h3 h4
  omega

lemma pair_T {x d u v : ℕ} (hd : 1 ≤ d) (hu : u ∈ T x d) (hv : v ∈ T x d) (h : u < v) :
    (u = x ∧ v = x + d) ∨ (u = x ∧ v = x + 2 * d) ∨ (u = x + d ∧ v = x + 2 * d) := by
  rw [mem_T] at hu hv
  omega

/-- Two different 3-term progressions whose union has at most 4 elements. -/
lemma two_T {x d y e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hne : ¬ (x = y ∧ d = e))
    (hcard : (T x d ∪ T y e).card ≤ 4) :
    ∃ z g, 1 ≤ g ∧ (T x d ∪ T y e = QB z g ∨ T x d ∪ T y e = QC1 z g ∨
      T x d ∪ T y e = QC2 z g) := by
  have hi : 1 < (T x d ∩ T y e).card := by
    have := card_union_add_card_inter (T x d) (T y e)
    rw [card_T x d hd, card_T y e he] at this
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hi
  rw [mem_inter] at hu hv
  obtain ⟨u, v, hu, hv, hlt⟩ :
      ∃ u v, (u ∈ T x d ∧ u ∈ T y e) ∧ (v ∈ T x d ∧ v ∈ T y e) ∧ u < v := by
    rcases Nat.lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, hu, hv, h⟩
    · exact ⟨v, u, hv, hu, h⟩
  have c1 := pair_T hd hu.1 hv.1 hlt
  have c2 := pair_T he hu.2 hv.2 hlt
  have cases : (y = x ∧ d = 2 * e) ∨ (x = y + e ∧ d = e) ∨ (y = x ∧ e = 2 * d) ∨
      (x = y + e ∧ e = 2 * d) ∨ (y = x + d ∧ e = d) ∨ (y = x + d ∧ d = 2 * e) := by
    rcases c1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases c2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact absurd ⟨by omega, by omega⟩ hne
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact absurd ⟨by omega, by omega⟩ hne
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    · exact absurd ⟨by omega, by omega⟩ hne
  rcases cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨x, e, he, Or.inr (Or.inl ?_)⟩
    ext w; simp only [mem_union, mem_T, mem_QC1]; omega
  · refine ⟨y, e, he, Or.inl ?_⟩
    ext w; simp only [mem_union, mem_T, mem_QB]; omega
  · refine ⟨x, d, hd, Or.inr (Or.inl ?_)⟩
    ext w; simp only [mem_union, mem_T, mem_QC1]; omega
  · refine ⟨y, d, hd, Or.inr (Or.inr ?_)⟩
    ext w; simp only [mem_union, mem_T, mem_QC2]; omega
  · refine ⟨x, d, hd, Or.inl ?_⟩
    ext w; simp only [mem_union, mem_T, mem_QB]; omega
  · refine ⟨x, e, he, Or.inr (Or.inr ?_)⟩
    ext w; simp only [mem_union, mem_T, mem_QC2]; omega

lemma T_sub_QB {x g y e : ℕ} (hg : 1 ≤ g) (he : 1 ≤ e) (h : T y e ⊆ QB x g) :
    (y = x ∧ e = g) ∨ (y = x + g ∧ e = g) := by
  have h1 := mem_QB.mp (h (mem_T.mpr (Or.inl rfl)))
  have h2 := mem_QB.mp (h (mem_T.mpr (Or.inr (Or.inl rfl))))
  have h3 := mem_QB.mp (h (mem_T.mpr (Or.inr (Or.inr rfl))))
  omega

lemma T_sub_QC1 {x g y e : ℕ} (hg : 1 ≤ g) (he : 1 ≤ e) (h : T y e ⊆ QC1 x g) :
    (y = x ∧ e = g) ∨ (y = x ∧ e = 2 * g) := by
  have h1 := mem_QC1.mp (h (mem_T.mpr (Or.inl rfl)))
  have h2 := mem_QC1.mp (h (mem_T.mpr (Or.inr (Or.inl rfl))))
  have h3 := mem_QC1.mp (h (mem_T.mpr (Or.inr (Or.inr rfl))))
  omega

lemma T_sub_QC2 {x g y e : ℕ} (hg : 1 ≤ g) (he : 1 ≤ e) (h : T y e ⊆ QC2 x g) :
    (y = x ∧ e = 2 * g) ∨ (y = x + 2 * g ∧ e = g) := by
  have h1 := mem_QC2.mp (h (mem_T.mpr (Or.inl rfl)))
  have h2 := mem_QC2.mp (h (mem_T.mpr (Or.inr (Or.inl rfl))))
  have h3 := mem_QC2.mp (h (mem_T.mpr (Or.inr (Or.inr rfl))))
  omega

lemma QB_inj {x g y h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) (e : QB x g = QB y h) : x = y ∧ g = h := by
  have h1 : x ∈ QB y h := e ▸ mem_QB.mpr (Or.inl rfl)
  have h2 : y ∈ QB x g := e ▸ mem_QB.mpr (Or.inl rfl)
  have h3 : x + 3 * g ∈ QB y h := e ▸ mem_QB.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4 : y + 3 * h ∈ QB x g := e ▸ mem_QB.mpr (Or.inr (Or.inr (Or.inr rfl)))
  rw [mem_QB] at h1 h2 h3 h4
  omega

lemma QC1_inj {x g y h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) (e : QC1 x g = QC1 y h) :
    x = y ∧ g = h := by
  have h1 : x ∈ QC1 y h := e ▸ mem_QC1.mpr (Or.inl rfl)
  have h2 : y ∈ QC1 x g := e ▸ mem_QC1.mpr (Or.inl rfl)
  have h3 : x + 4 * g ∈ QC1 y h := e ▸ mem_QC1.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4 : y + 4 * h ∈ QC1 x g := e ▸ mem_QC1.mpr (Or.inr (Or.inr (Or.inr rfl)))
  rw [mem_QC1] at h1 h2 h3 h4
  omega

lemma QC2_inj {x g y h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) (e : QC2 x g = QC2 y h) :
    x = y ∧ g = h := by
  have h1 : x ∈ QC2 y h := e ▸ mem_QC2.mpr (Or.inl rfl)
  have h2 : y ∈ QC2 x g := e ▸ mem_QC2.mpr (Or.inl rfl)
  have h3 : x + 4 * g ∈ QC2 y h := e ▸ mem_QC2.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4 : y + 4 * h ∈ QC2 x g := e ▸ mem_QC2.mpr (Or.inr (Or.inr (Or.inr rfl)))
  rw [mem_QC2] at h1 h2 h3 h4
  omega

lemma QB_ne_QC1 {x g y h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) : QB x g ≠ QC1 y h := by
  intro e
  have h1 : x ∈ QC1 y h := e ▸ mem_QB.mpr (Or.inl rfl)
  have h2 : y ∈ QB x g := e ▸ mem_QC1.mpr (Or.inl rfl)
  have h3 : x + 3 * g ∈ QC1 y h := e ▸ mem_QB.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4 : y + 4 * h ∈ QB x g := e ▸ mem_QC1.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h5 : x + g ∈ QC1 y h := e ▸ mem_QB.mpr (Or.inr (Or.inl rfl))
  rw [mem_QC1] at h1 h3 h5
  rw [mem_QB] at h2 h4
  omega

lemma QB_ne_QC2 {x g y h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) : QB x g ≠ QC2 y h := by
  intro e
  have h1 : x ∈ QC2 y h := e ▸ mem_QB.mpr (Or.inl rfl)
  have h2 : y ∈ QB x g := e ▸ mem_QC2.mpr (Or.inl rfl)
  have h3 : x + 3 * g ∈ QC2 y h := e ▸ mem_QB.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4 : y + 4 * h ∈ QB x g := e ▸ mem_QC2.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h5 : x + g ∈ QC2 y h := e ▸ mem_QB.mpr (Or.inr (Or.inl rfl))
  rw [mem_QC2] at h1 h3 h5
  rw [mem_QB] at h2 h4
  omega

lemma QC1_ne_QC2 {x g y h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) : QC1 x g ≠ QC2 y h := by
  intro e
  have h1 : x ∈ QC2 y h := e ▸ mem_QC1.mpr (Or.inl rfl)
  have h2 : y ∈ QC1 x g := e ▸ mem_QC2.mpr (Or.inl rfl)
  have h3 : x + 4 * g ∈ QC2 y h := e ▸ mem_QC1.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4 : y + 4 * h ∈ QC1 x g := e ▸ mem_QC2.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h5 : x + g ∈ QC2 y h := e ▸ mem_QC1.mpr (Or.inr (Or.inl rfl))
  rw [mem_QC2] at h1 h3 h5
  rw [mem_QC1] at h2 h4
  omega


/-! ### Lines in the plane -/

abbrev Pt := ℕ × ℕ

/-- The point at position `x` of row (`b = true`) or column (`b = false`) number `c`. -/
def line (b : Bool) (c x : ℕ) : Pt := if b then (x, c) else (c, x)

/-- A set of positions placed on a line. -/
def ln (b : Bool) (c : ℕ) (A : Finset ℕ) : Finset Pt := A.image (line b c)

lemma line_inj (b : Bool) (c : ℕ) : Function.Injective (line b c) := by
  intro x y h
  cases b <;> simp [line] at h <;> exact h

lemma line_two {b b' : Bool} {c c' x x' y y' : ℕ} (h1 : line b c x = line b' c' y)
    (h2 : line b c x' = line b' c' y') (hne : x ≠ x') : b = b' ∧ c = c' := by
  cases b <;> cases b' <;> simp [line] at h1 h2 ⊢ <;> omega

lemma mem_ln {p : Pt} {b : Bool} {c : ℕ} {A : Finset ℕ} :
    p ∈ ln b c A ↔ ∃ x ∈ A, line b c x = p := by
  simp only [ln, mem_image]

lemma card_ln (b : Bool) (c : ℕ) (A : Finset ℕ) : (ln b c A).card = A.card :=
  card_image_of_injective _ (line_inj b c)

lemma ln_union (b : Bool) (c : ℕ) (A A' : Finset ℕ) :
    ln b c (A ∪ A') = ln b c A ∪ ln b c A' := image_union _ _

lemma ln_sub_iff {b : Bool} {c : ℕ} {A A' : Finset ℕ} : ln b c A ⊆ ln b c A' ↔ A ⊆ A' :=
  image_subset_image_iff (line_inj b c)

lemma ln_inj {b : Bool} {c : ℕ} {A A' : Finset ℕ} (h : ln b c A = ln b c A') : A = A' :=
  image_injective (line_inj b c) h

lemma ln_sub {b b' : Bool} {c c' : ℕ} {A A' : Finset ℕ} (h : ln b c A ⊆ ln b' c' A')
    (hA : 1 < A.card) : b = b' ∧ c = c' ∧ A ⊆ A' := by
  obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.mp hA
  obtain ⟨y, hy, e1⟩ := mem_ln.mp (h (mem_ln.mpr ⟨x, hx, rfl⟩))
  obtain ⟨y', hy', e2⟩ := mem_ln.mp (h (mem_ln.mpr ⟨x', hx', rfl⟩))
  obtain ⟨rfl, rfl⟩ := line_two e1.symm e2.symm hne
  exact ⟨rfl, rfl, ln_sub_iff.mp h⟩

lemma ln_inter_two {b b' : Bool} {c c' : ℕ} {A A' : Finset ℕ}
    (h : 1 < (ln b c A ∩ ln b' c' A').card) : b = b' ∧ c = c' := by
  obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp h
  rw [mem_inter] at hp hq
  obtain ⟨x, _, rfl⟩ := mem_ln.mp hp.1
  obtain ⟨y, _, e1⟩ := mem_ln.mp hp.2
  obtain ⟨x', _, rfl⟩ := mem_ln.mp hq.1
  obtain ⟨y', _, e2⟩ := mem_ln.mp hq.2
  exact line_two e1.symm e2.symm (fun h => hne (by rw [h]))

/-! ### Parameters -/

/-- Pairs `(x, d)` with `d ≥ 1` and `x + k d < n`. -/
def I (k n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter (fun xd => 1 ≤ xd.2 ∧ xd.1 + k * xd.2 < n)

lemma mem_I {k n x d : ℕ} : (x, d) ∈ I k n ↔ x < n ∧ d < n ∧ 1 ≤ d ∧ x + k * d < n := by
  simp only [I, mem_filter, mem_product, mem_range, and_assoc]

lemma card_I (k n : ℕ) (hk : 1 ≤ k) : (I k n).card = S k n := by
  unfold I S
  rw [card_filter, sum_product, ← sum_range_reflect (fun y => y / k) n]
  refine sum_congr rfl (fun x hx => ?_)
  rw [mem_range] at hx
  rw [← card_filter]
  have : (range n).filter (fun d => 1 ≤ d ∧ x + k * d < n) = Icc 1 ((n - 1 - x) / k) := by
    ext d
    simp only [mem_filter, mem_range, mem_Icc]
    rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm d k]
    have hkd : d ≤ k * d := Nat.le_mul_of_pos_left d hk
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1, by omega⟩
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- A line (direction and number) together with a pair `(x, d)`. -/
def J (k n : ℕ) : Finset (Bool × ℕ × ℕ × ℕ) := (univ : Finset Bool) ×ˢ (range n ×ˢ I k n)

lemma mem_J {k n : ℕ} {b : Bool} {c x d : ℕ} :
    (b, c, x, d) ∈ J k n ↔ c < n ∧ x < n ∧ d < n ∧ 1 ≤ d ∧ x + k * d < n := by
  simp only [J, mem_product, mem_univ, true_and, mem_range, mem_I]

lemma card_J (k n : ℕ) (hk : 1 ≤ k) : (J k n).card = 2 * (n * S k n) := by
  simp only [J, card_product, card_univ, Fintype.card_bool, card_range, card_I k n hk]

def tri (j : Bool × ℕ × ℕ × ℕ) : Finset Pt := ln j.1 j.2.1 (T j.2.2.1 j.2.2.2)
def qB (j : Bool × ℕ × ℕ × ℕ) : Finset Pt := ln j.1 j.2.1 (QB j.2.2.1 j.2.2.2)
def qC1 (j : Bool × ℕ × ℕ × ℕ) : Finset Pt := ln j.1 j.2.1 (QC1 j.2.2.1 j.2.2.2)
def qC2 (j : Bool × ℕ × ℕ × ℕ) : Finset Pt := ln j.1 j.2.1 (QC2 j.2.2.1 j.2.2.2)

lemma tri_mk (b : Bool) (c x d : ℕ) : tri (b, c, x, d) = ln b c (T x d) := rfl
lemma qB_mk (b : Bool) (c x d : ℕ) : qB (b, c, x, d) = ln b c (QB x d) := rfl
lemma qC1_mk (b : Bool) (c x d : ℕ) : qC1 (b, c, x, d) = ln b c (QC1 x d) := rfl
lemma qC2_mk (b : Bool) (c x d : ℕ) : qC2 (b, c, x, d) = ln b c (QC2 x d) := rfl

/-- The triples of points in arithmetic progression on a row or a column. -/
def Bad3 (n : ℕ) : Finset (Finset Pt) := (J 2 n).image tri

/-- The 4-sets that contain two such triples. -/
def TwoAP (n : ℕ) : Finset (Finset Pt) :=
  (J 3 n).image qB ∪ ((J 4 n).image qC1 ∪ (J 4 n).image qC2)

lemma tri_injOn (n : ℕ) : Set.InjOn tri (J 2 n : Set (Bool × ℕ × ℕ × ℕ)) := by
  rintro ⟨b, c, x, d⟩ hj ⟨b', c', y, e⟩ hj' h
  rw [mem_coe, mem_J] at hj hj'
  have h' : ln b c (T x d) = ln b' c' (T y e) := h
  obtain ⟨rfl, rfl, -⟩ := ln_sub h'.subset (by rw [card_T x d hj.2.2.2.1]; norm_num)
  obtain ⟨rfl, rfl⟩ := T_inj hj.2.2.2.1 hj'.2.2.2.1 (ln_inj h')
  rfl

lemma qB_injOn (n : ℕ) : Set.InjOn qB (J 3 n : Set (Bool × ℕ × ℕ × ℕ)) := by
  rintro ⟨b, c, x, d⟩ hj ⟨b', c', y, e⟩ hj' h
  rw [mem_coe, mem_J] at hj hj'
  have h' : ln b c (QB x d) = ln b' c' (QB y e) := h
  obtain ⟨rfl, rfl, -⟩ := ln_sub h'.subset (by rw [card_QB x d hj.2.2.2.1]; norm_num)
  obtain ⟨rfl, rfl⟩ := QB_inj hj.2.2.2.1 hj'.2.2.2.1 (ln_inj h')
  rfl

lemma qC1_injOn (n : ℕ) : Set.InjOn qC1 (J 4 n : Set (Bool × ℕ × ℕ × ℕ)) := by
  rintro ⟨b, c, x, d⟩ hj ⟨b', c', y, e⟩ hj' h
  rw [mem_coe, mem_J] at hj hj'
  have h' : ln b c (QC1 x d) = ln b' c' (QC1 y e) := h
  obtain ⟨rfl, rfl, -⟩ := ln_sub h'.subset (by rw [card_QC1 x d hj.2.2.2.1]; norm_num)
  obtain ⟨rfl, rfl⟩ := QC1_inj hj.2.2.2.1 hj'.2.2.2.1 (ln_inj h')
  rfl

lemma qC2_injOn (n : ℕ) : Set.InjOn qC2 (J 4 n : Set (Bool × ℕ × ℕ × ℕ)) := by
  rintro ⟨b, c, x, d⟩ hj ⟨b', c', y, e⟩ hj' h
  rw [mem_coe, mem_J] at hj hj'
  have h' : ln b c (QC2 x d) = ln b' c' (QC2 y e) := h
  obtain ⟨rfl, rfl, -⟩ := ln_sub h'.subset (by rw [card_QC2 x d hj.2.2.2.1]; norm_num)
  obtain ⟨rfl, rfl⟩ := QC2_inj hj.2.2.2.1 hj'.2.2.2.1 (ln_inj h')
  rfl

lemma card_Bad3 (n : ℕ) : (Bad3 n).card = 2 * (n * S 2 n) := by
  rw [Bad3, card_image_of_injOn (tri_injOn n), card_J 2 n (by norm_num)]

lemma card_TwoAP (n : ℕ) :
    (TwoAP n).card = 2 * (n * S 3 n) + (2 * (n * S 4 n) + 2 * (n * S 4 n)) := by
  have hd2 : Disjoint ((J 4 n).image qC1) ((J 4 n).image qC2) := by
    rw [disjoint_left]
    intro s h1 h2
    obtain ⟨⟨b, c, x, g⟩, hj, rfl⟩ := mem_image.mp h1
    obtain ⟨⟨b', c', y, h⟩, hj', e⟩ := mem_image.mp h2
    rw [mem_J] at hj hj'
    have e' : ln b' c' (QC2 y h) = ln b c (QC1 x g) := e
    obtain ⟨rfl, rfl, -⟩ := ln_sub e'.subset (by rw [card_QC2 y h hj'.2.2.2.1]; norm_num)
    exact QC1_ne_QC2 hj.2.2.2.1 hj'.2.2.2.1 (ln_inj e').symm
  have hd1 : Disjoint ((J 3 n).image qB) ((J 4 n).image qC1 ∪ (J 4 n).image qC2) := by
    rw [disjoint_union_right]
    constructor
    · rw [disjoint_left]
      intro s h1 h2
      obtain ⟨⟨b, c, x, g⟩, hj, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨b', c', y, h⟩, hj', e⟩ := mem_image.mp h2
      rw [mem_J] at hj hj'
      have e' : ln b' c' (QC1 y h) = ln b c (QB x g) := e
      obtain ⟨rfl, rfl, -⟩ := ln_sub e'.subset (by rw [card_QC1 y h hj'.2.2.2.1]; norm_num)
      exact QB_ne_QC1 hj.2.2.2.1 hj'.2.2.2.1 (ln_inj e').symm
    · rw [disjoint_left]
      intro s h1 h2
      obtain ⟨⟨b, c, x, g⟩, hj, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨b', c', y, h⟩, hj', e⟩ := mem_image.mp h2
      rw [mem_J] at hj hj'
      have e' : ln b' c' (QC2 y h) = ln b c (QB x g) := e
      obtain ⟨rfl, rfl, -⟩ := ln_sub e'.subset (by rw [card_QC2 y h hj'.2.2.2.1]; norm_num)
      exact QB_ne_QC2 hj.2.2.2.1 hj'.2.2.2.1 (ln_inj e').symm
  rw [TwoAP, card_union_of_disjoint hd1, card_union_of_disjoint hd2,
    card_image_of_injOn (qB_injOn n), card_image_of_injOn (qC1_injOn n),
    card_image_of_injOn (qC2_injOn n), card_J 3 n (by norm_num), card_J 4 n (by norm_num)]

/-! ### The grid and the 4-sets -/

def box (n : ℕ) : Finset Pt := range n ×ˢ range n

lemma mem_box {n : ℕ} {p : Pt} : p ∈ box n ↔ p.1 < n ∧ p.2 < n := by
  simp only [box, mem_product, mem_range]

lemma card_box (n : ℕ) : (box n).card = n * n := by
  simp only [box, card_product, card_range]

lemma ln_sub_box {n : ℕ} {b : Bool} {c : ℕ} {A : Finset ℕ} (hc : c < n)
    (hA : ∀ x ∈ A, x < n) : ln b c A ⊆ box n := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_ln.mp hp
  rw [mem_box]
  cases b <;> simp [line, hc, hA x hx]

lemma card_supersets {α : Type*} [DecidableEq α] (U t : Finset α) (ht : t ⊆ U) :
    ((U.powersetCard (t.card + 1)).filter (fun s => t ⊆ s)).card = U.card - t.card := by
  rw [← card_sdiff_of_subset ht]
  symm
  apply card_bij (fun w _ => insert w t)
  · intro w hw
    rw [mem_sdiff] at hw
    rw [mem_filter, mem_powersetCard]
    exact ⟨⟨insert_subset hw.1 ht, card_insert_of_notMem hw.2⟩, subset_insert _ _⟩
  · intro w hw w' hw' h
    rw [mem_sdiff] at hw hw'
    have hmem : w ∈ insert w' t := h ▸ mem_insert_self w t
    rcases mem_insert.mp hmem with h1 | h1
    · exact h1
    · exact absurd h1 hw.2
  · intro s hs
    rw [mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsU, hcard⟩, hts⟩ := hs
    have h1 : (s \ t).card = 1 := by
      rw [card_sdiff_of_subset hts]
      omega
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hws : w ∈ s \ t := by
      rw [hw]
      exact mem_singleton_self w
    rw [mem_sdiff] at hws
    refine ⟨w, mem_sdiff.mpr ⟨hsU hws.1, hws.2⟩, ?_⟩
    rw [insert_eq, ← hw, sdiff_union_of_subset hts]

/-- The 4-subsets of the grid. -/
def Q (n : ℕ) : Finset (Finset Pt) := (box n).powersetCard 4

/-- The progressions contained in a set. -/
def K (n : ℕ) (s : Finset Pt) : Finset (Finset Pt) := (Bad3 n).filter (fun t => t ⊆ s)

lemma tri_sub_box {n : ℕ} {j : Bool × ℕ × ℕ × ℕ} (hj : j ∈ J 2 n) : tri j ⊆ box n := by
  obtain ⟨b, c, x, d⟩ := j
  rw [mem_J] at hj
  rw [tri_mk]
  apply ln_sub_box hj.1
  intro w hw
  rw [mem_T] at hw
  omega

lemma card_tri {n : ℕ} {j : Bool × ℕ × ℕ × ℕ} (hj : j ∈ J 2 n) : (tri j).card = 3 := by
  obtain ⟨b, c, x, d⟩ := j
  rw [mem_J] at hj
  rw [tri_mk, card_ln, card_T _ _ hj.2.2.2.1]

lemma sum_K (n : ℕ) : ∑ s ∈ Q n, (K n s).card = 2 * (n * S 2 n) * (n * n - 3) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q n) (t := Bad3 n)
    (fun s t => t ⊆ s)
  have h2 : ∀ t ∈ Bad3 n, ((Q n).bipartiteBelow (fun s t => t ⊆ s) t).card = n * n - 3 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    have := card_supersets (box n) (tri j) (tri_sub_box hj)
    rw [card_tri hj, card_box] at this
    exact this
  rw [sum_congr rfl h2, sum_const, card_Bad3, smul_eq_mul] at h
  exact h

lemma K_of_twoAP {n : ℕ} {s : Finset Pt} (hs : s ∈ TwoAP n) : s ∈ Q n ∧ (K n s).card = 2 := by
  rw [TwoAP, mem_union, mem_union] at hs
  rcases hs with hs | hs | hs
  · obtain ⟨⟨b, c, x, g⟩, hj, rfl⟩ := mem_image.mp hs
    rw [mem_J] at hj
    obtain ⟨hc, hx, hg, hg1, hlt⟩ := hj
    constructor
    · rw [Q, mem_powersetCard, qB_mk]
      refine ⟨ln_sub_box hc (fun w hw => by rw [mem_QB] at hw; omega), ?_⟩
      rw [card_ln, card_QB _ _ hg1]
    · have hK : K n (qB (b, c, x, g)) = {tri (b, c, x, g), tri (b, c, x + g, g)} := by
        ext t
        rw [K, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨ht, hsub⟩
          obtain ⟨⟨b', c', y, e⟩, hj', rfl⟩ := mem_image.mp ht
          rw [mem_J] at hj'
          have hsub' : ln b' c' (T y e) ⊆ ln b c (QB x g) := hsub
          obtain ⟨rfl, rfl, hT⟩ := ln_sub hsub' (by rw [card_T _ _ hj'.2.2.2.1]; norm_num)
          rcases T_sub_QB hg1 hj'.2.2.2.1 hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨mem_image.mpr ⟨(b, c, x, g), mem_J.mpr ⟨hc, hx, hg, hg1, by omega⟩, rfl⟩, by
              rw [tri_mk, qB_mk]
              exact ln_sub_iff.mpr (fun w hw => by rw [mem_T] at hw; rw [mem_QB]; omega)⟩
          · exact ⟨mem_image.mpr ⟨(b, c, x + g, g), mem_J.mpr ⟨hc, by omega, hg, hg1, by omega⟩,
              rfl⟩, by
              rw [tri_mk, qB_mk]
              exact ln_sub_iff.mpr (fun w hw => by rw [mem_T] at hw; rw [mem_QB]; omega)⟩
      rw [hK, card_pair]
      intro h
      have h' : ln b c (T x g) = ln b c (T (x + g) g) := h
      have := T_inj hg1 hg1 (ln_inj h')
      omega
  · obtain ⟨⟨b, c, x, g⟩, hj, rfl⟩ := mem_image.mp hs
    rw [mem_J] at hj
    obtain ⟨hc, hx, hg, hg1, hlt⟩ := hj
    constructor
    · rw [Q, mem_powersetCard, qC1_mk]
      refine ⟨ln_sub_box hc (fun w hw => by rw [mem_QC1] at hw; omega), ?_⟩
      rw [card_ln, card_QC1 _ _ hg1]
    · have hK : K n (qC1 (b, c, x, g)) = {tri (b, c, x, g), tri (b, c, x, 2 * g)} := by
        ext t
        rw [K, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨ht, hsub⟩
          obtain ⟨⟨b', c', y, e⟩, hj', rfl⟩ := mem_image.mp ht
          rw [mem_J] at hj'
          have hsub' : ln b' c' (T y e) ⊆ ln b c (QC1 x g) := hsub
          obtain ⟨rfl, rfl, hT⟩ := ln_sub hsub' (by rw [card_T _ _ hj'.2.2.2.1]; norm_num)
          rcases T_sub_QC1 hg1 hj'.2.2.2.1 hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨mem_image.mpr ⟨(b, c, x, g), mem_J.mpr ⟨hc, hx, hg, hg1, by omega⟩, rfl⟩, by
              rw [tri_mk, qC1_mk]
              exact ln_sub_iff.mpr (fun w hw => by rw [mem_T] at hw; rw [mem_QC1]; omega)⟩
          · exact ⟨mem_image.mpr ⟨(b, c, x, 2 * g), mem_J.mpr ⟨hc, hx, by omega, by omega,
              by omega⟩, rfl⟩, by
              rw [tri_mk, qC1_mk]
              exact ln_sub_iff.mpr (fun w hw => by rw [mem_T] at hw; rw [mem_QC1]; omega)⟩
      rw [hK, card_pair]
      intro h
      have h' : ln b c (T x g) = ln b c (T x (2 * g)) := h
      have := T_inj hg1 (by omega) (ln_inj h')
      omega
  · obtain ⟨⟨b, c, x, g⟩, hj, rfl⟩ := mem_image.mp hs
    rw [mem_J] at hj
    obtain ⟨hc, hx, hg, hg1, hlt⟩ := hj
    constructor
    · rw [Q, mem_powersetCard, qC2_mk]
      refine ⟨ln_sub_box hc (fun w hw => by rw [mem_QC2] at hw; omega), ?_⟩
      rw [card_ln, card_QC2 _ _ hg1]
    · have hK : K n (qC2 (b, c, x, g)) = {tri (b, c, x, 2 * g), tri (b, c, x + 2 * g, g)} := by
        ext t
        rw [K, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨ht, hsub⟩
          obtain ⟨⟨b', c', y, e⟩, hj', rfl⟩ := mem_image.mp ht
          rw [mem_J] at hj'
          have hsub' : ln b' c' (T y e) ⊆ ln b c (QC2 x g) := hsub
          obtain ⟨rfl, rfl, hT⟩ := ln_sub hsub' (by rw [card_T _ _ hj'.2.2.2.1]; norm_num)
          rcases T_sub_QC2 hg1 hj'.2.2.2.1 hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨mem_image.mpr ⟨(b, c, x, 2 * g), mem_J.mpr ⟨hc, hx, by omega, by omega,
              by omega⟩, rfl⟩, by
              rw [tri_mk, qC2_mk]
              exact ln_sub_iff.mpr (fun w hw => by rw [mem_T] at hw; rw [mem_QC2]; omega)⟩
          · exact ⟨mem_image.mpr ⟨(b, c, x + 2 * g, g), mem_J.mpr ⟨hc, by omega, hg, hg1,
              by omega⟩, rfl⟩, by
              rw [tri_mk, qC2_mk]
              exact ln_sub_iff.mpr (fun w hw => by rw [mem_T] at hw; rw [mem_QC2]; omega)⟩
      rw [hK, card_pair]
      intro h
      have h' : ln b c (T x (2 * g)) = ln b c (T (x + 2 * g) g) := h
      have := T_inj (by omega) hg1 (ln_inj h')
      omega

lemma twoAP_of_K {n : ℕ} {s : Finset Pt} (hs : s ∈ Q n) (hK : 1 < (K n s).card) :
    s ∈ TwoAP n := by
  obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp hK
  rw [K, mem_filter] at ht1 ht2
  obtain ⟨⟨b, c, x, d⟩, hj, rfl⟩ := mem_image.mp ht1.1
  obtain ⟨⟨b', c', y, e⟩, hj', rfl⟩ := mem_image.mp ht2.1
  rw [mem_J] at hj hj'
  rw [Q, mem_powersetCard] at hs
  have h1 : ln b c (T x d) ⊆ s := ht1.2
  have h2 : ln b' c' (T y e) ⊆ s := ht2.2
  have hU : (ln b c (T x d) ∪ ln b' c' (T y e)).card ≤ 4 :=
    hs.2 ▸ card_le_card (union_subset h1 h2)
  have hI : 1 < (ln b c (T x d) ∩ ln b' c' (T y e)).card := by
    have := card_union_add_card_inter (ln b c (T x d)) (ln b' c' (T y e))
    rw [card_ln, card_ln, card_T _ _ hj.2.2.2.1, card_T _ _ hj'.2.2.2.1] at this
    omega
  obtain ⟨rfl, rfl⟩ := ln_inter_two hI
  rw [← ln_union, card_ln] at hU
  have hne' : ¬ (x = y ∧ d = e) := by
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  obtain ⟨z, g, hg, hq⟩ := two_T hj.2.2.2.1 hj'.2.2.2.1 hne' hU
  have hsub : ln b c (T x d ∪ T y e) ⊆ s := by
    rw [ln_union]
    exact union_subset h1 h2
  have hlt : ∀ w ∈ T x d ∪ T y e, w < n := by
    intro w hw
    rw [mem_union, mem_T, mem_T] at hw
    omega
  rcases hq with hq | hq | hq
  · rw [hq] at hsub hlt
    have hs' : ln b c (QB z g) = s :=
      eq_of_subset_of_card_le hsub (by rw [card_ln, card_QB _ _ hg, hs.2])
    have hz := hlt (z + 3 * g) (mem_QB.mpr (Or.inr (Or.inr (Or.inr rfl))))
    rw [← hs', TwoAP]
    exact mem_union_left _ (mem_image.mpr ⟨(b, c, z, g),
      mem_J.mpr ⟨hj.1, by omega, by omega, hg, hz⟩, rfl⟩)
  · rw [hq] at hsub hlt
    have hs' : ln b c (QC1 z g) = s :=
      eq_of_subset_of_card_le hsub (by rw [card_ln, card_QC1 _ _ hg, hs.2])
    have hz := hlt (z + 4 * g) (mem_QC1.mpr (Or.inr (Or.inr (Or.inr rfl))))
    rw [← hs', TwoAP]
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(b, c, z, g),
      mem_J.mpr ⟨hj.1, by omega, by omega, hg, hz⟩, rfl⟩))
  · rw [hq] at hsub hlt
    have hs' : ln b c (QC2 z g) = s :=
      eq_of_subset_of_card_le hsub (by rw [card_ln, card_QC2 _ _ hg, hs.2])
    have hz := hlt (z + 4 * g) (mem_QC2.mpr (Or.inr (Or.inr (Or.inr rfl))))
    rw [← hs', TwoAP]
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(b, c, z, g),
      mem_J.mpr ⟨hj.1, by omega, by omega, hg, hz⟩, rfl⟩))

/-! ### The count -/

lemma line_true (c x : ℕ) : line true c x = (x, c) := rfl
lemma line_false (c x : ℕ) : line false c x = (c, x) := rfl

def bad' (p q r : Pt) : Prop :=
  (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p.2 = q.2 ∧ q.2 = r.2 ∧ p.1 + r.1 = 2 * q.1) ∨
  (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p.1 = q.1 ∧ q.1 = r.1 ∧ p.2 + r.2 = 2 * q.2)

def good' (s : Finset Pt) : Prop := ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, ¬ bad' p q r

lemma good_iff {n : ℕ} {s : Finset Pt} (hs : s ∈ Q n) : good' s ↔ K n s = ∅ := by
  rw [Q, mem_powersetCard] at hs
  constructor
  · intro hg
    rw [K, filter_eq_empty_iff]
    intro t ht hts
    obtain ⟨⟨b, c, x, d⟩, hj, rfl⟩ := mem_image.mp ht
    rw [mem_J] at hj
    have hts' : ln b c (T x d) ⊆ s := hts
    have hp : line b c x ∈ s := hts' (mem_ln.mpr ⟨x, mem_T.mpr (Or.inl rfl), rfl⟩)
    have hq : line b c (x + d) ∈ s :=
      hts' (mem_ln.mpr ⟨x + d, mem_T.mpr (Or.inr (Or.inl rfl)), rfl⟩)
    have hr : line b c (x + 2 * d) ∈ s :=
      hts' (mem_ln.mpr ⟨x + 2 * d, mem_T.mpr (Or.inr (Or.inr rfl)), rfl⟩)
    refine hg _ hp _ hq _ hr ?_
    unfold bad'
    cases b
    · right
      rw [line_false, line_false, line_false]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl, ?_⟩
      · have := congrArg Prod.snd h
        dsimp only at this
        omega
      · have := congrArg Prod.snd h
        dsimp only at this
        omega
      · have := congrArg Prod.snd h
        dsimp only at this
        omega
      · dsimp only
        omega
    · left
      rw [line_true, line_true, line_true]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl, ?_⟩
      · have := congrArg Prod.fst h
        dsimp only at this
        omega
      · have := congrArg Prod.fst h
        dsimp only at this
        omega
      · have := congrArg Prod.fst h
        dsimp only at this
        omega
      · dsimp only
        omega
  · intro hK p hp q hq r hr hbad
    have key : ∀ (b : Bool) (c x d : ℕ), 1 ≤ d → line b c x ∈ s → line b c (x + d) ∈ s →
        line b c (x + 2 * d) ∈ s → False := by
      intro b c x d hd h1 h2 h3
      have hb1 := mem_box.mp (hs.1 h1)
      have hb3 := mem_box.mp (hs.1 h3)
      have hj : (b, c, x, d) ∈ J 2 n := by
        rw [mem_J]
        cases b
        · rw [line_false] at hb1 hb3
          simp only at hb1 hb3
          omega
        · rw [line_true] at hb1 hb3
          simp only at hb1 hb3
          omega
      have hmem : tri (b, c, x, d) ∈ K n s := by
        rw [K, mem_filter]
        refine ⟨mem_image.mpr ⟨_, hj, rfl⟩, ?_⟩
        intro w hw
        obtain ⟨u, hu, rfl⟩ := mem_ln.mp hw
        rw [mem_T] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      rw [hK] at hmem
      exact absurd hmem (notMem_empty _)
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    obtain ⟨r1, r2⟩ := r
    rcases hbad with ⟨hpq, hpr, hqr, e1, e2, e3⟩ | ⟨hpq, hpr, hqr, e1, e2, e3⟩
    · dsimp only at e1 e2 e3
      subst e1
      subst e2
      have hne : p1 ≠ r1 := fun h => hpr (by rw [h])
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd : p1 + (q1 - p1) = q1 := by omega
        have hd2 : p1 + 2 * (q1 - p1) = r1 := by omega
        exact key true p2 p1 (q1 - p1) (by omega) (by rw [line_true]; exact hp)
          (by rw [hd, line_true]; exact hq) (by rw [hd2, line_true]; exact hr)
      · have hd : r1 + (q1 - r1) = q1 := by omega
        have hd2 : r1 + 2 * (q1 - r1) = p1 := by omega
        exact key true p2 r1 (q1 - r1) (by omega) (by rw [line_true]; exact hr)
          (by rw [hd, line_true]; exact hq) (by rw [hd2, line_true]; exact hp)
    · dsimp only at e1 e2 e3
      subst e1
      subst e2
      have hne : p2 ≠ r2 := fun h => hpr (by rw [h])
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd : p2 + (q2 - p2) = q2 := by omega
        have hd2 : p2 + 2 * (q2 - p2) = r2 := by omega
        exact key false p1 p2 (q2 - p2) (by omega) (by rw [line_false]; exact hp)
          (by rw [hd, line_false]; exact hq) (by rw [hd2, line_false]; exact hr)
      · have hd : r2 + (q2 - r2) = q2 := by omega
        have hd2 : r2 + 2 * (q2 - r2) = p2 := by omega
        exact key false p1 r2 (q2 - r2) (by omega) (by rw [line_false]; exact hr)
          (by rw [hd, line_false]; exact hq) (by rw [hd2, line_false]; exact hp)

lemma count (n : ℕ) :
    ((Q n).filter good').card + 2 * (n * S 2 n) * (n * n - 3) =
      (n * n).choose 4 + (2 * (n * S 3 n) + (2 * (n * S 4 n) + 2 * (n * S 4 n))) := by
  have hpt : ∀ s ∈ Q n, (K n s).card =
      (if good' s then 0 else 1) + (if s ∈ TwoAP n then 1 else 0) := by
    intro s hs
    by_cases h2 : s ∈ TwoAP n
    · have h2' := (K_of_twoAP h2).2
      have hg : ¬ good' s := by
        rw [good_iff hs]
        intro h0
        rw [h0] at h2'
        simp at h2'
      rw [if_neg hg, if_pos h2, h2']
    · have hle : (K n s).card ≤ 1 := by
        by_contra hc
        exact h2 (twoAP_of_K hs (by omega))
      by_cases hg : good' s
      · rw [if_pos hg, if_neg h2, (good_iff hs).mp hg]
        rfl
      · rw [if_neg hg, if_neg h2]
        have : (K n s).card ≠ 0 := by
          rw [Ne, card_eq_zero, ← good_iff hs]
          exact hg
        omega
  have h1 := sum_K n
  rw [sum_congr rfl hpt, sum_add_distrib] at h1
  have h3 : ∑ s ∈ Q n, (if good' s then 0 else 1) =
      ((Q n).filter (fun s => ¬ good' s)).card := by
    rw [card_filter]
    refine sum_congr rfl (fun s _ => ?_)
    by_cases h : good' s <;> simp [h]
  have h4 : ∑ s ∈ Q n, (if s ∈ TwoAP n then 1 else 0) = (TwoAP n).card := by
    rw [← card_filter]
    congr 1
    ext s
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(K_of_twoAP h).1, h⟩⟩
  have h5 := card_filter_add_card_filter_not (s := Q n) good'
  have hQ : (Q n).card = (n * n).choose 4 := by
    rw [Q, card_powersetCard, card_box]
  rw [hQ] at h5
  rw [h3, h4, card_TwoAP] at h1
  omega

/-! ### Transfer from `Fin n × Fin n` -/

def emb (n : ℕ) : Fin n × Fin n ↪ Pt :=
  ⟨fun p => (p.1.val, p.2.val), by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩

lemma bad_iff {n : ℕ} (p q r : Fin n × Fin n) :
    bad' (emb n p) (emb n q) (emb n r) ↔ badTriple n p q r := by
  have hne : ∀ a b : Fin n × Fin n, emb n a ≠ emb n b ↔ a ≠ b :=
    fun a b => (emb n).injective.ne_iff
  have h1 : ∀ a b : Fin n × Fin n, (emb n a).1 = (emb n b).1 ↔ a.1 = b.1 :=
    fun a b => Fin.val_inj
  have h2 : ∀ a b : Fin n × Fin n, (emb n a).2 = (emb n b).2 ↔ a.2 = b.2 :=
    fun a b => Fin.val_inj
  unfold bad' badTriple
  rw [hne, hne, hne, h1, h1, h2, h2]
  rfl

lemma transfer (n : ℕ) : a296998 n = ((Q n).filter good').card := by
  unfold a296998 subsets
  apply card_bij (fun s _ => s.map (emb n))
  · intro s hs
    obtain ⟨hcard, hg⟩ := (mem_filter.mp hs).2
    rw [mem_filter, Q, mem_powersetCard]
    refine ⟨⟨?_, by rw [card_map]; exact hcard⟩, ?_⟩
    · intro p hp
      obtain ⟨a, _, rfl⟩ := mem_map.mp hp
      rw [mem_box]
      exact ⟨a.1.isLt, a.2.isLt⟩
    · intro p hp q hq r hr
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hp
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hq
      obtain ⟨c, hc, rfl⟩ := mem_map.mp hr
      rw [bad_iff]
      exact hg a ha b hb c hc
  · intro s _ s' _ h
    exact map_injective (emb n) h
  · intro t ht
    rw [mem_filter, Q, mem_powersetCard] at ht
    obtain ⟨⟨hbox, hcard⟩, hg⟩ := ht
    have hmap : (univ.filter (fun a : Fin n × Fin n => emb n a ∈ t)).map (emb n) = t := by
      ext p
      rw [mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (mem_filter.mp ha).2
      · intro hp
        have hb := mem_box.mp (hbox hp)
        exact ⟨(⟨p.1, hb.1⟩, ⟨p.2, hb.2⟩), mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
    refine ⟨univ.filter (fun a : Fin n × Fin n => emb n a ∈ t), ?_, hmap⟩
    rw [mem_filter]
    refine ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩
    · rw [← card_map (emb n), hmap]
      exact hcard
    · intro a ha b hb c hc
      rw [← bad_iff]
      exact hg _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc).2

lemma a_eq (n : ℕ) : (a296998 n : ℤ) = F n := by
  have h := count n
  rw [← transfer] at h
  have hsub : ((2 * (n * S 2 n) * (n * n - 3) : ℕ) : ℤ) =
      2 * n * S 2 n * ((n : ℤ) ^ 2 - 3) := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [S]
    · have h3 : 3 ≤ n * n := by nlinarith
      push_cast [Nat.cast_sub h3]
      ring
  have h' : ((a296998 n + 2 * (n * S 2 n) * (n * n - 3) : ℕ) : ℤ) =
      (((n * n).choose 4 + (2 * (n * S 3 n) + (2 * (n * S 4 n) + 2 * (n * S 4 n))) : ℕ) : ℤ) := by
    rw [h]
  rw [Nat.cast_add, hsub] at h'
  unfold F
  rw [sq n]
  push_cast at h' ⊢
  linarith


end A296998Corrected

end

open OMA.S_oeis_a296998 A296998Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a296998.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 21 := ⟨n - 21, by omega⟩
  simp only [Nat.add_sub_cancel, a_eq,
    show k + 21 - 1 = k + 20 from rfl,
    show k + 21 - 2 = k + 19 from rfl,
    show k + 21 - 3 = k + 18 from rfl,
    show k + 21 - 4 = k + 17 from rfl,
    show k + 21 - 5 = k + 16 from rfl,
    show k + 21 - 6 = k + 15 from rfl,
    show k + 21 - 8 = k + 13 from rfl,
    show k + 21 - 9 = k + 12 from rfl,
    show k + 21 - 10 = k + 11 from rfl,
    show k + 21 - 11 = k + 10 from rfl,
    show k + 21 - 12 = k + 9 from rfl,
    show k + 21 - 13 = k + 8 from rfl,
    show k + 21 - 15 = k + 6 from rfl,
    show k + 21 - 16 = k + 5 from rfl,
    show k + 21 - 17 = k + 4 from rfl,
    show k + 21 - 18 = k + 3 from rfl,
    show k + 21 - 19 = k + 2 from rfl,
    show k + 21 - 20 = k + 1 from rfl]
  exact F_rec k

