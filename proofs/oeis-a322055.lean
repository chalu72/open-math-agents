import OMAStatements.S_oeis_a322055

import Mathlib

/-!
# OEIS A322055: Barker's recurrence on the correct range

Explicit turn-on times of all cells; the second difference with step 4 of the cell count is constant (288).
-/

namespace A322055Corrected
open OMA.S_oeis_a322055 PowerSeries

def kab (x : ℤ) : ℤ := if x < 0 then -x else x

def kV (w x y : ℤ) : ℤ :=
  if y ≤ 5 then (if y ≤ 0 then (0) else if y ≤ 1 then (if x ≤ 0 then w + 1 else 2) else if y ≤ 2 then (if x ≤ 0 then 2 else if x ≤ 1 then 1 else 4) else if y ≤ 3 then (if x ≤ 0 then w + 1 else if x ≤ 1 then 2 else if x ≤ 2 then w + 1 else 2) else if y ≤ 4 then (if x ≤ 0 then 2 else if x ≤ 1 then w + 1 else if x ≤ 2 then 2 else if x ≤ 3 then 3 else 4) else (if x ≤ 0 then w + 1 else if x ≤ 1 then w + 1 else if x ≤ 2 then w + 1 else if x ≤ 3 then w + 1 else if x ≤ 4 then 3 else w + 1))
  else if y - 2 * x ≤ -3 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1)
  else if 9 ≤ y - 2 * x then (if y % 8 ≤ 3 then (if y % 8 ≤ 1 then (if y % 8 ≤ 0 then (if x % 2 ≤ 0 then 4 * (y / 8) + 0 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2)) else (if y % 8 ≤ 2 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2))) else (if y % 8 ≤ 5 then (if y % 8 ≤ 4 then (if x % 2 ≤ 0 then 4 * (y / 8) + 2 else 4 * (y / 8) + 3) else w + 1) else (if y % 8 ≤ 6 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 4))))
  else (if y % 8 ≤ 3 then (if y % 8 ≤ 1 then (if y % 8 ≤ 0 then (if y - 2 * x ≤ -1 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 0 else w + 1)) else (if y - 2 * x ≤ -2 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2))) else (if y % 8 ≤ 2 then (if y - 2 * x ≤ 3 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 1)) else (if y - 2 * x ≤ 0 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2)))) else (if y % 8 ≤ 5 then (if y % 8 ≤ 4 then (if y - 2 * x ≤ 5 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else if y - 2 * x ≤ 6 then w + 1 else if y - 2 * x ≤ 7 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 2 else 4 * (y / 8) + 3)) else (if y - 2 * x ≤ 2 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else if y - 2 * x ≤ 3 then 4 * (y / 8) + 4 else if y - 2 * x ≤ 4 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else w + 1)) else (if y % 8 ≤ 6 then (if y - 2 * x ≤ 5 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3) else if y - 2 * x ≤ 6 then w + 1 else (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3)) else (if y - 2 * x ≤ 0 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 4)))))

def kW (w x y : ℤ) : ℤ := if kab x ≤ kab y then kV w (kab x) (kab y) else kV w (kab y) (kab x)

def knb (t x y : ℤ) : ℕ :=
  (if kW t (x + 1) (y + 2) ≤ t then (1 : ℤ) else 0).toNat + (if kW t (x + 2) (y + 1) ≤ t then (1 : ℤ) else 0).toNat +
    (if kW t (x - 1) (y + 2) ≤ t then (1 : ℤ) else 0).toNat + (if kW t (x - 2) (y + 1) ≤ t then (1 : ℤ) else 0).toNat +
    (if kW t (x + 1) (y - 2) ≤ t then (1 : ℤ) else 0).toNat + (if kW t (x + 2) (y - 1) ≤ t then (1 : ℤ) else 0).toNat +
    (if kW t (x - 1) (y - 2) ≤ t then (1 : ℤ) else 0).toNat + (if kW t (x - 2) (y - 1) ≤ t then (1 : ℤ) else 0).toNat

def kStep (t x y : ℤ) : Prop :=
  kW (t + 1) x y ≤ t + 1 ↔ (kW t x y ≤ t ∨ knb t x y = 1 ∨ knb t x y = 2)

def kP (x y : ℤ) : Prop := (kW 0 x y ≤ 0 ↔ x = 0 ∧ y = 0) ∧ ∀ t : ℤ, 0 ≤ t → kStep t x y

theorem kW_oct (w x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) : kW w x y = kV w x y := by
  unfold kW kab
  rw [if_neg (show ¬ x < 0 by omega), if_neg (show ¬ y < 0 by omega), if_pos h1]

theorem kVs_0_0 (w x y : ℤ) (hx : x = 0) (hy : y = 0) : kV w x y = 0 := by
  subst hx hy; unfold kV; omega
theorem kVs_0_1 (w x y : ℤ) (hx : x = 0) (hy : y = 1) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_1_1 (w x y : ℤ) (hx : x = 1) (hy : y = 1) : kV w x y = 2 := by
  subst hx hy; unfold kV; omega
theorem kVs_0_2 (w x y : ℤ) (hx : x = 0) (hy : y = 2) : kV w x y = 2 := by
  subst hx hy; unfold kV; omega
theorem kVs_1_2 (w x y : ℤ) (hx : x = 1) (hy : y = 2) : kV w x y = 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_2_2 (w x y : ℤ) (hx : x = 2) (hy : y = 2) : kV w x y = 4 := by
  subst hx hy; unfold kV; omega
theorem kVs_0_3 (w x y : ℤ) (hx : x = 0) (hy : y = 3) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_1_3 (w x y : ℤ) (hx : x = 1) (hy : y = 3) : kV w x y = 2 := by
  subst hx hy; unfold kV; omega
theorem kVs_2_3 (w x y : ℤ) (hx : x = 2) (hy : y = 3) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_3_3 (w x y : ℤ) (hx : x = 3) (hy : y = 3) : kV w x y = 2 := by
  subst hx hy; unfold kV; omega
theorem kVs_0_4 (w x y : ℤ) (hx : x = 0) (hy : y = 4) : kV w x y = 2 := by
  subst hx hy; unfold kV; omega
theorem kVs_1_4 (w x y : ℤ) (hx : x = 1) (hy : y = 4) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_2_4 (w x y : ℤ) (hx : x = 2) (hy : y = 4) : kV w x y = 2 := by
  subst hx hy; unfold kV; omega
theorem kVs_3_4 (w x y : ℤ) (hx : x = 3) (hy : y = 4) : kV w x y = 3 := by
  subst hx hy; unfold kV; omega
theorem kVs_4_4 (w x y : ℤ) (hx : x = 4) (hy : y = 4) : kV w x y = 4 := by
  subst hx hy; unfold kV; omega
theorem kVs_0_5 (w x y : ℤ) (hx : x = 0) (hy : y = 5) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_1_5 (w x y : ℤ) (hx : x = 1) (hy : y = 5) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_2_5 (w x y : ℤ) (hx : x = 2) (hy : y = 5) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_3_5 (w x y : ℤ) (hx : x = 3) (hy : y = 5) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVs_4_5 (w x y : ℤ) (hx : x = 4) (hy : y = 5) : kV w x y = 3 := by
  subst hx hy; unfold kV; omega
theorem kVs_5_5 (w x y : ℤ) (hx : x = 5) (hy : y = 5) : kV w x y = w + 1 := by
  subst hx hy; unfold kV; omega
theorem kVhi (w x y : ℤ) (h6 : 6 ≤ y) : kV w x y = (if y - 2 * x ≤ -3 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1)
  else if 9 ≤ y - 2 * x then (if y % 8 ≤ 3 then (if y % 8 ≤ 1 then (if y % 8 ≤ 0 then (if x % 2 ≤ 0 then 4 * (y / 8) + 0 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2)) else (if y % 8 ≤ 2 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2))) else (if y % 8 ≤ 5 then (if y % 8 ≤ 4 then (if x % 2 ≤ 0 then 4 * (y / 8) + 2 else 4 * (y / 8) + 3) else w + 1) else (if y % 8 ≤ 6 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 4))))
  else (if y % 8 ≤ 3 then (if y % 8 ≤ 1 then (if y % 8 ≤ 0 then (if y - 2 * x ≤ -1 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 0 else w + 1)) else (if y - 2 * x ≤ -2 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2))) else (if y % 8 ≤ 2 then (if y - 2 * x ≤ 3 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 1)) else (if y - 2 * x ≤ 0 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2)))) else (if y % 8 ≤ 5 then (if y % 8 ≤ 4 then (if y - 2 * x ≤ 5 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else if y - 2 * x ≤ 6 then w + 1 else if y - 2 * x ≤ 7 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 2 else 4 * (y / 8) + 3)) else (if y - 2 * x ≤ 2 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else if y - 2 * x ≤ 3 then 4 * (y / 8) + 4 else if y - 2 * x ≤ 4 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else w + 1)) else (if y % 8 ≤ 6 then (if y - 2 * x ≤ 5 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3) else if y - 2 * x ≤ 6 then w + 1 else (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3)) else (if y - 2 * x ≤ 0 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 4)))))) := by
  unfold kV; rw [if_neg (show ¬ y ≤ 5 by omega)]
theorem kVar_0 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 0) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then 4 * (y / 8) + 0 else w + 1) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_pos (show y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 1 by omega), if_pos (show y % 8 ≤ 0 by omega)]
theorem kVbr_0 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 0) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ -1 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 0 else w + 1)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_pos (show y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 1 by omega), if_pos (show y % 8 ≤ 0 by omega)]
theorem kVar_1 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 1) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_pos (show y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 1 by omega), if_neg (show ¬ y % 8 ≤ 0 by omega)]
theorem kVbr_1 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 1) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ -2 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_pos (show y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 1 by omega), if_neg (show ¬ y % 8 ≤ 0 by omega)]
theorem kVar_2 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 2) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 1) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_pos (show y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 1 by omega), if_pos (show y % 8 ≤ 2 by omega)]
theorem kVbr_2 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 2) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ 3 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 1)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_pos (show y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 1 by omega), if_pos (show y % 8 ≤ 2 by omega)]
theorem kVar_3 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 3) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_pos (show y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 1 by omega), if_neg (show ¬ y % 8 ≤ 2 by omega)]
theorem kVbr_3 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 3) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ 0 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 2)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_pos (show y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 1 by omega), if_neg (show ¬ y % 8 ≤ 2 by omega)]
theorem kVar_4 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 4) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then 4 * (y / 8) + 2 else 4 * (y / 8) + 3) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_neg (show ¬ y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 5 by omega), if_pos (show y % 8 ≤ 4 by omega)]
theorem kVbr_4 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 4) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ 5 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else if y - 2 * x ≤ 6 then w + 1 else if y - 2 * x ≤ 7 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then 4 * (y / 8) + 2 else 4 * (y / 8) + 3)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_neg (show ¬ y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 5 by omega), if_pos (show y % 8 ≤ 4 by omega)]
theorem kVar_5 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 5) (he : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_neg (show ¬ y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 5 by omega), if_neg (show ¬ y % 8 ≤ 4 by omega)]
theorem kVbr_5 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 5) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ 2 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else if y - 2 * x ≤ 3 then 4 * (y / 8) + 4 else if y - 2 * x ≤ 4 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else w + 1) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_neg (show ¬ y % 8 ≤ 3 by omega), if_pos (show y % 8 ≤ 5 by omega), if_neg (show ¬ y % 8 ≤ 4 by omega)]
theorem kVar_6 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 6) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_neg (show ¬ y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 5 by omega), if_pos (show y % 8 ≤ 6 by omega)]
theorem kVbr_6 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 6) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ 5 then (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3) else if y - 2 * x ≤ 6 then w + 1 else (if x % 2 ≤ 0 then 4 * (y / 8) + 4 else 4 * (y / 8) + 3)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_neg (show ¬ y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 5 by omega), if_pos (show y % 8 ≤ 6 by omega)]
theorem kVar_7 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 7) (he : 9 ≤ y - 2 * x) : kV w x y = (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 4) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_pos he, if_neg (show ¬ y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 5 by omega), if_neg (show ¬ y % 8 ≤ 6 by omega)]
theorem kVbr_7 (w x y : ℤ) (h6 : 6 ≤ y) (hr : y % 8 = 7) (h1 : -2 ≤ y - 2 * x) (h2 : y - 2 * x ≤ 8) : kV w x y = (if y - 2 * x ≤ 0 then (if (x + y - 2) % 6 ≤ 0 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 1 then 2 * ((x + y - 2) / 6) + 1 else if (x + y - 2) % 6 ≤ 2 then 2 * ((x + y - 2) / 6) + 2 else if (x + y - 2) % 6 ≤ 3 then w + 1 else if (x + y - 2) % 6 ≤ 4 then 2 * ((x + y - 2) / 6) + 2 else w + 1) else (if x % 2 ≤ 0 then w + 1 else 4 * (y / 8) + 4)) := by
  rw [kVhi w x y h6, if_neg (show ¬ y - 2 * x ≤ -3 by omega), if_neg (show ¬ 9 ≤ y - 2 * x by omega), if_neg (show ¬ y % 8 ≤ 3 by omega), if_neg (show ¬ y % 8 ≤ 5 by omega), if_neg (show ¬ y % 8 ≤ 6 by omega)]
theorem kVA_0_0 (w x y q : ℤ) (g0 : y = 8 * q + 0) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 0 := by
  rw [kVar_0 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_0_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 0) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 0 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 0) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_0_0 w x y q b0 b1 b2 b3)
theorem kVD_0_0 (w x y q : ℤ) (g0 : y = 8 * q + 0) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 0 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 0 := by
  rw [kVbr_0 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_0_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 0) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (0 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 0 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 0) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (0 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_0_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_0_1 (w x y q : ℤ) (g0 : y = 8 * q + 0) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVar_0 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_0_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 0) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 0) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_0_1 w x y q b0 b1 b2 b3)
theorem kVD_0_1 (w x y q : ℤ) (g0 : y = 8 * q + 0) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 0 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = w + 1 := by
  rw [kVbr_0 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_0_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 0) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (0 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 0) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (0 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_0_1 w x y q b0 b1 b2 b3 b4)
theorem kVA_1_0 (w x y q : ℤ) (g0 : y = 8 * q + 1) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVar_1 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_1_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 1) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 1) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_1_0 w x y q b0 b1 b2 b3)
theorem kVD_1_0 (w x y q : ℤ) (g0 : y = 8 * q + 1) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : -1 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = w + 1 := by
  rw [kVbr_1 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_1_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 1) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-1 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 1) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (-1 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_1_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_1_1 (w x y q : ℤ) (g0 : y = 8 * q + 1) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 2 := by
  rw [kVar_1 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_1_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 1) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 1) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_1_1 w x y q b0 b1 b2 b3)
theorem kVD_1_1 (w x y q : ℤ) (g0 : y = 8 * q + 1) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : -1 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 2 := by
  rw [kVbr_1 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_1_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 1) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-1 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 1) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (-1 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_1_1 w x y q b0 b1 b2 b3 b4)
theorem kVA_2_0 (w x y q : ℤ) (g0 : y = 8 * q + 2) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 4 := by
  rw [kVar_2 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_2_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 2) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 2) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_2_0 w x y q b0 b1 b2 b3)
theorem kVD_2_0 (w x y q : ℤ) (g0 : y = 8 * q + 2) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 4 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 4 := by
  rw [kVbr_2 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_2_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 2) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (4 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 2) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (4 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_2_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_2_1 (w x y q : ℤ) (g0 : y = 8 * q + 2) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 1 := by
  rw [kVar_2 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_2_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 2) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 2) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_2_1 w x y q b0 b1 b2 b3)
theorem kVD_2_1 (w x y q : ℤ) (g0 : y = 8 * q + 2) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 4 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 1 := by
  rw [kVbr_2 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_2_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 2) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (4 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 2) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (4 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_2_1 w x y q b0 b1 b2 b3 b4)
theorem kVA_3_0 (w x y q : ℤ) (g0 : y = 8 * q + 3) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVar_3 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_3_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 3) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 3) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_3_0 w x y q b0 b1 b2 b3)
theorem kVD_3_0 (w x y q : ℤ) (g0 : y = 8 * q + 3) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 1 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = w + 1 := by
  rw [kVbr_3 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_3_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 3) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (1 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 3) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (1 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_3_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_3_1 (w x y q : ℤ) (g0 : y = 8 * q + 3) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 2 := by
  rw [kVar_3 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_3_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 3) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 3) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_3_1 w x y q b0 b1 b2 b3)
theorem kVD_3_1 (w x y q : ℤ) (g0 : y = 8 * q + 3) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 1 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 2 := by
  rw [kVbr_3 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_3_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 3) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (1 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 3) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (1 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_3_1 w x y q b0 b1 b2 b3 b4)
theorem kVA_4_0 (w x y q : ℤ) (g0 : y = 8 * q + 4) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 2 := by
  rw [kVar_4 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_4_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 4) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 4) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_4_0 w x y q b0 b1 b2 b3)
theorem kVD_4_0 (w x y q : ℤ) (g0 : y = 8 * q + 4) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 8 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 2 := by
  rw [kVbr_4 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_4_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 4) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (8 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 4) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (8 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_4_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_4_1 (w x y q : ℤ) (g0 : y = 8 * q + 4) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 3 := by
  rw [kVar_4 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_4_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 4) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 3 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 4) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_4_1 w x y q b0 b1 b2 b3)
theorem kVD_4_1 (w x y q : ℤ) (g0 : y = 8 * q + 4) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 8 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 3 := by
  rw [kVbr_4 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_4_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 4) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (8 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 3 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 4) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (8 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_4_1 w x y q b0 b1 b2 b3 b4)
theorem kVA_5_0 (w x y q : ℤ) (g0 : y = 8 * q + 5) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVar_5 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_5_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 5) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 5) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_5_0 w x y q b0 b1 b2 b3)
theorem kVD_5_0 (w x y q : ℤ) (g0 : y = 8 * q + 5) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 5 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = w + 1 := by
  rw [kVbr_5 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_5_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 5) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (5 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 5) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (5 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_5_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_5_1 (w x y q : ℤ) (g0 : y = 8 * q + 5) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVar_5 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_5_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 5) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 5) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_5_1 w x y q b0 b1 b2 b3)
theorem kVD_5_1 (w x y q : ℤ) (g0 : y = 8 * q + 5) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 5 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = w + 1 := by
  rw [kVbr_5 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_5_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 5) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (5 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 5) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (5 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_5_1 w x y q b0 b1 b2 b3 b4)
theorem kVA_6_0 (w x y q : ℤ) (g0 : y = 8 * q + 6) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 4 := by
  rw [kVar_6 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_6_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 6) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 6) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_6_0 w x y q b0 b1 b2 b3)
theorem kVD_6_0 (w x y q : ℤ) (g0 : y = 8 * q + 6) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) (g5 : y - 2 * x ≠ 6) : kV w x y = 4 * q + 4 := by
  rw [kVbr_6 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_6_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 6) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 6) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_6_0 w x y q b0 b1 b2 b3 b4 b5)
theorem kVA_6_1 (w x y q : ℤ) (g0 : y = 8 * q + 6) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 3 := by
  rw [kVar_6 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_6_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 6) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 3 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 6) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_6_1 w x y q b0 b1 b2 b3)
theorem kVD_6_1 (w x y q : ℤ) (g0 : y = 8 * q + 6) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) (g5 : y - 2 * x ≠ 6) : kV w x y = 4 * q + 3 := by
  rw [kVbr_6 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_6_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 6) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = 4 * q + 3 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 6) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_6_1 w x y q b0 b1 b2 b3 b4 b5)
theorem kVA_7_0 (w x y q : ℤ) (g0 : y = 8 * q + 7) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = w + 1 := by
  rw [kVar_7 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_7_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 7) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 7) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_7_0 w x y q b0 b1 b2 b3)
theorem kVD_7_0 (w x y q : ℤ) (g0 : y = 8 * q + 7) (g1 : x % 2 = 0) (g2 : 6 ≤ y) (g3 : 1 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = w + 1 := by
  rw [kVbr_7 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_7_0 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 7) ∨ ¬ (x % 2 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (1 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 7) ∧ (x % 2 = 0) ∧ (6 ≤ y) ∧ (1 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_7_0 w x y q b0 b1 b2 b3 b4)
theorem kVA_7_1 (w x y q : ℤ) (g0 : y = 8 * q + 7) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 9 ≤ y - 2 * x) : kV w x y = 4 * q + 4 := by
  rw [kVar_7 w x y g2 (by omega) g3]
  all_goals omega
theorem kWoA_7_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 7) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (9 ≤ y - 2 * x))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 7) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (9 ≤ y - 2 * x) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVA_7_1 w x y q b0 b1 b2 b3)
theorem kVD_7_1 (w x y q : ℤ) (g0 : y = 8 * q + 7) (g1 : x % 2 = 1) (g2 : 6 ≤ y) (g3 : 1 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 8) : kV w x y = 4 * q + 4 := by
  rw [kVbr_7 w x y g2 (by omega) (by omega) g4]
  all_goals omega
theorem kWoD_7_1 (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 7) ∨ ¬ (x % 2 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (1 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 8))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 7) ∧ (x % 2 = 1) ∧ (6 ≤ y) ∧ (1 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 8) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVD_7_1 w x y q b0 b1 b2 b3 b4)
theorem kVB_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : 6 ≤ y) (g2 : y - 2 * x ≤ -3) : kV w x y = 2 * s + 2 := by
  rw [kVhi w x y g1, if_pos g2]
  all_goals omega
theorem kWoB_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x ≤ -3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (6 ≤ y) ∧ (y - 2 * x ≤ -3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVB_0 w x y s b0 b1 b2)
theorem kVB_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : 6 ≤ y) (g2 : y - 2 * x ≤ -3) : kV w x y = 2 * s + 1 := by
  rw [kVhi w x y g1, if_pos g2]
  all_goals omega
theorem kWoB_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x ≤ -3))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (6 ≤ y) ∧ (y - 2 * x ≤ -3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVB_1 w x y s b0 b1 b2)
theorem kVB_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : 6 ≤ y) (g2 : y - 2 * x ≤ -3) : kV w x y = 2 * s + 2 := by
  rw [kVhi w x y g1, if_pos g2]
  all_goals omega
theorem kWoB_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x ≤ -3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (6 ≤ y) ∧ (y - 2 * x ≤ -3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVB_2 w x y s b0 b1 b2)
theorem kVB_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : 6 ≤ y) (g2 : y - 2 * x ≤ -3) : kV w x y = w + 1 := by
  rw [kVhi w x y g1, if_pos g2]
  all_goals omega
theorem kWoB_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x ≤ -3))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (6 ≤ y) ∧ (y - 2 * x ≤ -3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVB_3 w x y s b0 b1 b2)
theorem kVB_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : 6 ≤ y) (g2 : y - 2 * x ≤ -3) : kV w x y = 2 * s + 2 := by
  rw [kVhi w x y g1, if_pos g2]
  all_goals omega
theorem kWoB_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x ≤ -3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (6 ≤ y) ∧ (y - 2 * x ≤ -3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVB_4 w x y s b0 b1 b2)
theorem kVB_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : 6 ≤ y) (g2 : y - 2 * x ≤ -3) : kV w x y = w + 1 := by
  rw [kVhi w x y g1, if_pos g2]
  all_goals omega
theorem kWoB_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x ≤ -3))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (6 ≤ y) ∧ (y - 2 * x ≤ -3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVB_5 w x y s b0 b1 b2)
theorem kVC_0_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -1) : kV w x y = 2 * s + 2 := by
  rw [kVbr_0 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_0_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -1))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -1) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_0_0 w x y s b0 b1 b2 b3 b4)
theorem kVC_0_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -1) : kV w x y = 2 * s + 1 := by
  rw [kVbr_0 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_0_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -1))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -1) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_0_1 w x y s b0 b1 b2 b3 b4)
theorem kVC_0_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -1) : kV w x y = 2 * s + 2 := by
  rw [kVbr_0 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_0_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -1))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -1) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_0_2 w x y s b0 b1 b2 b3 b4)
theorem kVC_0_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -1) : kV w x y = w + 1 := by
  rw [kVbr_0 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_0_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -1))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -1) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_0_3 w x y s b0 b1 b2 b3 b4)
theorem kVC_0_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -1) : kV w x y = 2 * s + 2 := by
  rw [kVbr_0 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_0_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -1))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -1) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_0_4 w x y s b0 b1 b2 b3 b4)
theorem kVC_0_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 0) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -1) : kV w x y = w + 1 := by
  rw [kVbr_0 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_0_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 0) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -1))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 0) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -1) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_0_5 w x y s b0 b1 b2 b3 b4)
theorem kVC_1_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -2) : kV w x y = 2 * s + 2 := by
  rw [kVbr_1 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_1_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -2))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -2) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_1_0 w x y s b0 b1 b2 b3 b4)
theorem kVC_1_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -2) : kV w x y = 2 * s + 1 := by
  rw [kVbr_1 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_1_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -2))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -2) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_1_1 w x y s b0 b1 b2 b3 b4)
theorem kVC_1_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -2) : kV w x y = 2 * s + 2 := by
  rw [kVbr_1 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_1_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -2))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -2) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_1_2 w x y s b0 b1 b2 b3 b4)
theorem kVC_1_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -2) : kV w x y = w + 1 := by
  rw [kVbr_1 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_1_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -2))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -2) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_1_3 w x y s b0 b1 b2 b3 b4)
theorem kVC_1_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -2) : kV w x y = 2 * s + 2 := by
  rw [kVbr_1 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_1_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -2))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -2) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_1_4 w x y s b0 b1 b2 b3 b4)
theorem kVC_1_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 1) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ -2) : kV w x y = w + 1 := by
  rw [kVbr_1 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_1_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 1) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ -2))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 1) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ -2) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_1_5 w x y s b0 b1 b2 b3 b4)
theorem kVC_2_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 2) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 3) : kV w x y = 2 * s + 2 := by
  rw [kVbr_2 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_2_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 2) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 2) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_2_0 w x y s b0 b1 b2 b3 b4)
theorem kVC_2_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 2) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 3) : kV w x y = 2 * s + 1 := by
  rw [kVbr_2 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_2_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 2) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 3))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 2) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_2_1 w x y s b0 b1 b2 b3 b4)
theorem kVC_2_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 2) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 3) : kV w x y = 2 * s + 2 := by
  rw [kVbr_2 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_2_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 2) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 2) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_2_2 w x y s b0 b1 b2 b3 b4)
theorem kVC_2_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 2) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 3) : kV w x y = w + 1 := by
  rw [kVbr_2 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_2_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 2) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 3))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 2) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_2_3 w x y s b0 b1 b2 b3 b4)
theorem kVC_2_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 2) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 3) : kV w x y = 2 * s + 2 := by
  rw [kVbr_2 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_2_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 2) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 2) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_2_4 w x y s b0 b1 b2 b3 b4)
theorem kVC_2_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 2) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 3) : kV w x y = w + 1 := by
  rw [kVbr_2 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_2_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 2) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 3))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 2) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_2_5 w x y s b0 b1 b2 b3 b4)
theorem kVC_3_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 3) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 2 := by
  rw [kVbr_3 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_3_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 3) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 3) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_3_0 w x y s b0 b1 b2 b3 b4)
theorem kVC_3_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 3) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 1 := by
  rw [kVbr_3 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_3_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 3) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 3) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_3_1 w x y s b0 b1 b2 b3 b4)
theorem kVC_3_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 3) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 2 := by
  rw [kVbr_3 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_3_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 3) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 3) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_3_2 w x y s b0 b1 b2 b3 b4)
theorem kVC_3_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 3) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = w + 1 := by
  rw [kVbr_3 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_3_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 3) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 3) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_3_3 w x y s b0 b1 b2 b3 b4)
theorem kVC_3_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 3) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 2 := by
  rw [kVbr_3 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_3_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 3) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 3) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_3_4 w x y s b0 b1 b2 b3 b4)
theorem kVC_3_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 3) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = w + 1 := by
  rw [kVbr_3 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_3_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 3) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 3) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_3_5 w x y s b0 b1 b2 b3 b4)
theorem kVC_4_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 4) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 7) (g5 : y - 2 * x ≠ 6) : kV w x y = 2 * s + 2 := by
  rw [kVbr_4 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_4_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 7) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 7) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_4_0 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_4_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 4) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 7) (g5 : y - 2 * x ≠ 6) : kV w x y = 2 * s + 1 := by
  rw [kVbr_4 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_4_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 7) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 7) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_4_1 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_4_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 4) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 7) (g5 : y - 2 * x ≠ 6) : kV w x y = 2 * s + 2 := by
  rw [kVbr_4 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_4_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 7) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 7) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_4_2 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_4_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 4) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 7) (g5 : y - 2 * x ≠ 6) : kV w x y = w + 1 := by
  rw [kVbr_4 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_4_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 7) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 7) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_4_3 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_4_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 4) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 7) (g5 : y - 2 * x ≠ 6) : kV w x y = 2 * s + 2 := by
  rw [kVbr_4 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_4_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 7) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 7) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_4_4 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_4_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 4) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 7) (g5 : y - 2 * x ≠ 6) : kV w x y = w + 1 := by
  rw [kVbr_4 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_4_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 7) ∨ ¬ (y - 2 * x ≠ 6))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 7) ∧ (y - 2 * x ≠ 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_4_5 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_5_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 5) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 4) (g5 : y - 2 * x ≠ 3) : kV w x y = 2 * s + 2 := by
  rw [kVbr_5 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_5_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 5) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 4) ∨ ¬ (y - 2 * x ≠ 3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 5) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 4) ∧ (y - 2 * x ≠ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_5_0 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_5_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 5) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 4) (g5 : y - 2 * x ≠ 3) : kV w x y = 2 * s + 1 := by
  rw [kVbr_5 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_5_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 5) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 4) ∨ ¬ (y - 2 * x ≠ 3))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 5) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 4) ∧ (y - 2 * x ≠ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_5_1 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_5_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 5) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 4) (g5 : y - 2 * x ≠ 3) : kV w x y = 2 * s + 2 := by
  rw [kVbr_5 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_5_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 5) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 4) ∨ ¬ (y - 2 * x ≠ 3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 5) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 4) ∧ (y - 2 * x ≠ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_5_2 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_5_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 5) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 4) (g5 : y - 2 * x ≠ 3) : kV w x y = w + 1 := by
  rw [kVbr_5 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_5_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 5) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 4) ∨ ¬ (y - 2 * x ≠ 3))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 5) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 4) ∧ (y - 2 * x ≠ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_5_3 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_5_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 5) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 4) (g5 : y - 2 * x ≠ 3) : kV w x y = 2 * s + 2 := by
  rw [kVbr_5 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_5_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 5) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 4) ∨ ¬ (y - 2 * x ≠ 3))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 5) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 4) ∧ (y - 2 * x ≠ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_5_4 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_5_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 5) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 4) (g5 : y - 2 * x ≠ 3) : kV w x y = w + 1 := by
  rw [kVbr_5 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_5_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 5) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 4) ∨ ¬ (y - 2 * x ≠ 3))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 5) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 4) ∧ (y - 2 * x ≠ 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_5_5 w x y s b0 b1 b2 b3 b4 b5)
theorem kVC_7_0 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 0) (g1 : y % 8 = 7) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 2 := by
  rw [kVbr_7 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_7_0 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 0) ∨ ¬ (y % 8 = 7) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 0) ∧ (y % 8 = 7) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_7_0 w x y s b0 b1 b2 b3 b4)
theorem kVC_7_1 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 1) (g1 : y % 8 = 7) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 1 := by
  rw [kVbr_7 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_7_1 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 1) ∨ ¬ (y % 8 = 7) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 1) ∧ (y % 8 = 7) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_7_1 w x y s b0 b1 b2 b3 b4)
theorem kVC_7_2 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 2) (g1 : y % 8 = 7) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 2 := by
  rw [kVbr_7 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_7_2 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 2) ∨ ¬ (y % 8 = 7) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 2) ∧ (y % 8 = 7) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_7_2 w x y s b0 b1 b2 b3 b4)
theorem kVC_7_3 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 3) (g1 : y % 8 = 7) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = w + 1 := by
  rw [kVbr_7 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_7_3 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 3) ∨ ¬ (y % 8 = 7) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 3) ∧ (y % 8 = 7) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_7_3 w x y s b0 b1 b2 b3 b4)
theorem kVC_7_4 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 4) (g1 : y % 8 = 7) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = 2 * s + 2 := by
  rw [kVbr_7 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_7_4 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 4) ∨ ¬ (y % 8 = 7) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = 2 * s + 2 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 4) ∧ (y % 8 = 7) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_7_4 w x y s b0 b1 b2 b3 b4)
theorem kVC_7_5 (w x y s : ℤ) (g0 : x + y - 2 = 6 * s + 5) (g1 : y % 8 = 7) (g2 : 6 ≤ y) (g3 : -2 ≤ y - 2 * x) (g4 : y - 2 * x ≤ 0) : kV w x y = w + 1 := by
  rw [kVbr_7 w x y g2 g1 g3 (by omega)]
  all_goals omega
theorem kWoC_7_5 (w x y s : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (x + y - 2 = 6 * s + 5) ∨ ¬ (y % 8 = 7) ∨ ¬ (6 ≤ y) ∨ ¬ (-2 ≤ y - 2 * x) ∨ ¬ (y - 2 * x ≤ 0))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (x + y - 2 = 6 * s + 5) ∧ (y % 8 = 7) ∧ (6 ≤ y) ∧ (-2 ≤ y - 2 * x) ∧ (y - 2 * x ≤ 0) := by omega
  obtain ⟨a0, a1, b0, b1, b2, b3, b4⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVC_7_5 w x y s b0 b1 b2 b3 b4)
theorem kVX_4 (w x y : ℤ) (g0 : y % 8 = 4) (g1 : 6 ≤ y) (g2 : y - 2 * x = 6) : kV w x y = w + 1 := by
  rw [kVbr_4 w x y g1 g0 (by omega) (by omega)]
  all_goals omega
theorem kWoX_4 (w x y : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y % 8 = 4) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x = 6))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y % 8 = 4) ∧ (6 ≤ y) ∧ (y - 2 * x = 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVX_4 w x y b0 b1 b2)
theorem kVX_6 (w x y : ℤ) (g0 : y % 8 = 6) (g1 : 6 ≤ y) (g2 : y - 2 * x = 6) : kV w x y = w + 1 := by
  rw [kVbr_6 w x y g1 g0 (by omega) (by omega)]
  all_goals omega
theorem kWoX_6 (w x y : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y % 8 = 6) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x = 6))) : kW w x y = w + 1 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y % 8 = 6) ∧ (6 ≤ y) ∧ (y - 2 * x = 6) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVX_6 w x y b0 b1 b2)
theorem kVY (w x y q : ℤ) (g0 : y = 8 * q + 5) (g1 : 6 ≤ y) (g2 : y - 2 * x = 3) : kV w x y = 4 * q + 4 := by
  rw [kVbr_5 w x y g1 (by omega) (by omega) (by omega)]
  all_goals omega
theorem kWoY (w x y q : ℤ) (h : ¬ (x < 0 ∨ y < x ∨ ¬ (y = 8 * q + 5) ∨ ¬ (6 ≤ y) ∨ ¬ (y - 2 * x = 3))) : kW w x y = 4 * q + 4 := by
  have h2 : 0 ≤ x ∧ x ≤ y ∧ (y = 8 * q + 5) ∧ (6 ≤ y) ∧ (y - 2 * x = 3) := by omega
  obtain ⟨a0, a1, b0, b1, b2⟩ := h2
  exact (kW_oct w x y a0 a1).trans (kVY w x y q b0 b1 b2)
theorem kW_g1 (w x y a b : ℤ) (ha : a = x ∨ a = -x) (hb : b = y ∨ b = -y) (h0 : 0 ≤ a) (h1 : a ≤ b) : kW w x y = kV w a b := by
  have e1 : kab x = a := by unfold kab; omega
  have e2 : kab y = b := by unfold kab; omega
  unfold kW
  rw [e1, e2, if_pos h1]
theorem kW_g2 (w x y a b : ℤ) (ha : a = x ∨ a = -x) (hb : b = y ∨ b = -y) (h0 : 0 ≤ b) (h1 : b < a) : kW w x y = kV w b a := by
  have e1 : kab x = a := by unfold kab; omega
  have e2 : kab y = b := by unfold kab; omega
  unfold kW
  rw [e1, e2, if_neg (show ¬ a ≤ b by omega)]

theorem kA_0_0_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_0_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_2_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_1_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_2_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_1_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_6_1 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_7_0 w (x + 2) (y - 1) (q - 1) (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_6_1 w _ _ (q - 1) (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_7_0 w _ _ (q - 1) (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_0_0_1 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_0_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_2_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_1_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_2_1 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_1_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_6_1 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_7_0 w (x + 2) (y - 1) (q - 1) (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_6_1 w (x - 1) (y - 2) (q - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_7_0 w (x - 2) (y - 1) (q - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_0_1_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_0_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_2_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_1_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_2_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_1_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_6_0 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_7_1 w (x + 2) (y - 1) (q - 1) (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_6_0 w (x - 1) (y - 2) (q - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_7_1 w _ _ (q - 1) (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_0_1_1 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_0_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_2_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_1_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_2_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_1_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_6_0 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_7_1 w (x + 2) (y - 1) (q - 1) (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_6_0 w (x - 1) (y - 2) (q - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_7_1 w (x - 2) (y - 1) (q - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_1_0_0 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_1_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_3_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_2_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_3_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_2_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_7_1 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_0_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_7_1 w _ _ (q - 1) (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_0_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_1_0_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_1_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_3_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_2_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_3_1 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_2_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_7_1 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_0_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_7_1 w (x - 1) (y - 2) (q - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_0_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_1_1_0 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_1_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_3_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_2_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_3_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_2_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_7_0 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_0_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_7_0 w (x - 1) (y - 2) (q - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_0_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_1_1_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_1_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_3_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_2_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_3_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_2_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_7_0 w (x + 1) (y - 2) (q - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_0_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_7_0 w (x - 1) (y - 2) (q - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_0_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_2_0_0 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_2_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_4_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_3_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_4_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_3_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_0_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_1_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_0_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_1_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_2_0_1 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_2_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_4_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_3_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_4_1 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_3_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_0_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_1_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_0_1 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_1_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_2_1_0 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_2_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_4_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_3_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_4_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_3_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_0_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_1_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_0_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_1_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_2_1_1 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_2_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_4_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_3_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_4_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_3_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_0_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_1_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_0_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_1_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_3_0_0 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_3_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_5_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_4_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_5_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_4_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_1_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_2_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_1_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_2_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_3_0_1 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_3_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_5_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_4_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_5_1 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_4_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_1_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_2_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_1_1 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_2_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_3_1_0 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_3_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_5_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_4_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_5_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_4_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_1_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_2_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_1_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_2_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_3_1_1 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_3_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_5_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_4_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_5_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_4_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_1_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_2_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_1_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_2_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_4_0_0 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_4_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_6_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_5_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_6_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_5_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_2_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_3_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_2_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_3_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_4_0_1 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_4_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_6_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_5_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_6_1 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_5_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_2_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_3_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_2_1 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_3_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_4_1_0 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_4_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_6_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_5_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_6_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_5_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_2_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_3_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_2_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_3_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_4_1_1 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_4_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_6_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_5_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_6_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_5_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_2_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_3_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_2_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_3_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_5_0_0 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_5_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_7_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_6_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_7_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_6_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_3_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_4_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_3_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_4_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_5_0_1 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_5_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_7_1 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_6_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_7_1 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_6_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_3_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_4_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_3_1 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_4_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_5_1_0 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_5_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_7_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_6_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_7_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_6_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_3_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_4_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_3_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_4_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_5_1_1 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_5_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_7_0 w (x + 1) (y + 2) q (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_6_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_7_0 w (x - 1) (y + 2) q (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_6_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_3_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_4_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_3_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_4_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_6_0_0 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_6_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_0_1 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_7_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_0_1 w _ _ (q + 1) (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_7_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_4_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_5_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_4_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_5_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_6_0_1 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_6_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_0_1 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_7_0 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_0_1 w (x - 1) (y + 2) (q + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_7_0 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_4_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_5_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_4_1 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_5_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_6_1_0 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_6_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_0_0 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_7_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_0_0 w (x - 1) (y + 2) (q + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_7_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_4_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_5_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_4_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_5_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_6_1_1 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_6_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_0_0 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_7_1 w (x + 2) (y + 1) q (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_0_0 w (x - 1) (y + 2) (q + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_7_1 w (x - 2) (y + 1) q (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_4_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_5_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_4_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_5_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_7_0_0 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 0) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_7_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_1_1 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_0_0 w (x + 2) (y + 1) (q + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => (kW_g1 w (x - 1) (y + 2) (-(x - 1)) (y + 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_1_1 w _ _ (q + 1) (by omega) (by omega) (by omega) (by omega))
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_0_0 w _ _ (q + 1) (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_5_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_6_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g1 w (x - 1) (y - 2) (-(x - 1)) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVA_5_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_6_0 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_7_0_1 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x % 2 = 0) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_7_0 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_1_1 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_0_0 w (x + 2) (y + 1) (q + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_1_1 w (x - 1) (y + 2) (q + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_0_0 w (x - 2) (y + 1) (q + 1) (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_5_1 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_6_0 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_5_1 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_6_0 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_7_1_0 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 1) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_7_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_1_0 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_0_1 w (x + 2) (y + 1) (q + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_1_0 w (x - 1) (y + 2) (q + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => (kW_g1 w (x - 2) (y + 1) (-(x - 2)) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_0_1 w _ _ (q + 1) (by omega) (by omega) (by omega) (by omega))
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_5_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_6_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_5_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => (kW_g1 w (x - 2) (y - 1) (-(x - 2)) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVA_6_1 w _ _ q (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kA_7_1_1 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x % 2 = 1) (hx2 : 2 ≤ x) (he : 14 ≤ y - 2 * x) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoA_7_1 w x y q (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoA_1_0 w (x + 1) (y + 2) (q + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoA_0_1 w (x + 2) (y + 1) (q + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoA_1_0 w (x - 1) (y + 2) (q + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoA_0_1 w (x - 2) (y + 1) (q + 1) (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoA_5_0 w (x + 1) (y - 2) q (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoA_6_1 w (x + 2) (y - 1) q (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoA_5_0 w (x - 1) (y - 2) q (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoA_6_1 w (x - 2) (y - 1) q (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctA (x y : ℤ) (h0 : 0 ≤ x) (hA : 14 ≤ y - 2 * x) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
  have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rcases hp with hp | hp
  · by_cases hx2 : 2 ≤ x
    · exact kA_0_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_0_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_0_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_0_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_1_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_1_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_1_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_1_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_2_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_2_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_2_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_2_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_3_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_3_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_3_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_3_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_4_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_4_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_4_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_4_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_5_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_5_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_5_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_5_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_6_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_6_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_6_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_6_1_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_7_0_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_7_0_0 x y (y / 8) (by omega) (by omega) hA
  · by_cases hx2 : 2 ≤ x
    · exact kA_7_1_1 x y (y / 8) (by omega) hp hx2 hA
    · exact kA_7_1_0 x y (y / 8) (by omega) (by omega) hA

theorem kB_0_0 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 0) (hd : y - x = 0) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_0 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_3 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => (kW_g2 w (x + 2) (y + 1) (x + 2) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_3 w _ _ s (by omega) (by omega) (by omega))
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_1 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_5 w (x - 2) (y + 1) (s - 1) (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_5 w _ _ (s - 1) (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_1 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g2 w (x - 1) (y - 2) (x - 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_3 w _ _ (s - 1) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_3 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_0_2 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 0) (hd : y - x = 2) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_0 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_3 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_3 w (x + 2) (y + 1) s (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_1 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_5 w (x - 2) (y + 1) (s - 1) (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_5 w _ _ (s - 1) (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_1 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_3 w (x - 1) (y - 2) (s - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_3 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_0_3 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 0) (hd : 3 ≤ y - x) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_0 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_3 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_3 w (x + 2) (y + 1) s (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_1 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_5 w (x - 2) (y + 1) (s - 1) (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoB_5 w (x + 1) (y - 2) (s - 1) (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoB_1 w (x + 2) (y - 1) s (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_3 w (x - 1) (y - 2) (s - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_3 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_1_1 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 1) (hd : y - x = 1) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_1 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_4 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_4 w (x + 2) (y + 1) s (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_2 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_0 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_0 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_2 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_4 w (x - 1) (y - 2) (s - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_4 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_1_3 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 1) (hd : 3 ≤ y - x) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_1 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_4 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_4 w (x + 2) (y + 1) s (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_2 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_0 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoB_0 w (x + 1) (y - 2) s (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoB_2 w (x + 2) (y - 1) s (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_4 w (x - 1) (y - 2) (s - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_4 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_2_0 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 2) (hd : y - x = 0) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_2 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_5 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => (kW_g2 w (x + 2) (y + 1) (x + 2) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_5 w _ _ s (by omega) (by omega) (by omega))
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_3 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_1 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_1 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_3 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g2 w (x - 1) (y - 2) (x - 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_5 w _ _ (s - 1) (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_5 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_2_2 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 2) (hd : y - x = 2) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_2 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_5 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_5 w (x + 2) (y + 1) s (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_3 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_1 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_1 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_3 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_5 w (x - 1) (y - 2) (s - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_5 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_2_3 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 2) (hd : 3 ≤ y - x) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_2 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_5 w (x + 1) (y + 2) s (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_5 w (x + 2) (y + 1) s (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_3 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_1 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoB_1 w (x + 1) (y - 2) s (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoB_3 w (x + 2) (y - 1) s (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_5 w (x - 1) (y - 2) (s - 1) (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_5 w (x - 2) (y - 1) (s - 1) (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_3_1 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 3) (hd : y - x = 1) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_3 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_0 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_0 w (x + 2) (y + 1) (s + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_4 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_2 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_2 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_4 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_0 w (x - 1) (y - 2) s (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_0 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_3_3 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 3) (hd : 3 ≤ y - x) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_3 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_0 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_0 w (x + 2) (y + 1) (s + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_4 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_2 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoB_2 w (x + 1) (y - 2) s (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoB_4 w (x + 2) (y - 1) s (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_0 w (x - 1) (y - 2) s (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_0 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_4_0 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 4) (hd : y - x = 0) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_4 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_1 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => (kW_g2 w (x + 2) (y + 1) (x + 2) (y + 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_1 w _ _ (s + 1) (by omega) (by omega) (by omega))
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_5 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_3 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_3 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_5 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => (kW_g2 w (x - 1) (y - 2) (x - 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_1 w _ _ s (by omega) (by omega) (by omega))
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_1 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_4_2 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 4) (hd : y - x = 2) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_4 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_1 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_1 w (x + 2) (y + 1) (s + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_5 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_3 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_3 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_5 w _ _ s (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_1 w (x - 1) (y - 2) s (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_1 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_4_3 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 4) (hd : 3 ≤ y - x) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_4 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_1 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_1 w (x + 2) (y + 1) (s + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_5 w (x - 1) (y + 2) s (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_3 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoB_3 w (x + 1) (y - 2) s (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoB_5 w (x + 2) (y - 1) s (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_1 w (x - 1) (y - 2) s (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_1 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_5_1 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 5) (hd : y - x = 1) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_5 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_2 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_2 w (x + 2) (y + 1) (s + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_0 w (x - 1) (y + 2) (s + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_4 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => (kW_g2 w (x + 1) (y - 2) (x + 1) (y - 2) (by omega) (by omega) (by omega) (by omega)).trans (kVB_4 w _ _ s (by omega) (by omega) (by omega))
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => (kW_g2 w (x + 2) (y - 1) (x + 2) (y - 1) (by omega) (by omega) (by omega) (by omega)).trans (kVB_0 w _ _ (s + 1) (by omega) (by omega) (by omega))
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_2 w (x - 1) (y - 2) s (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_2 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kB_5_3 (x y s : ℤ) (hs : x + y - 2 = 6 * s + 5) (hd : 3 ≤ y - x) (he : y - 2 * x ≤ -8) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kWoB_5 w x y s (by omega)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kWoB_2 w (x + 1) (y + 2) (s + 1) (by omega)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kWoB_2 w (x + 2) (y + 1) (s + 1) (by omega)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kWoB_0 w (x - 1) (y + 2) (s + 1) (by omega)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kWoB_4 w (x - 2) (y + 1) s (by omega)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kWoB_4 w (x + 1) (y - 2) s (by omega)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kWoB_0 w (x + 2) (y - 1) (s + 1) (by omega)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kWoB_2 w (x - 1) (y - 2) s (by omega)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kWoB_2 w (x - 2) (y - 1) s (by omega)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctB (x y : ℤ) (h1 : x ≤ y) (hB : y - 2 * x ≤ -8) : kP x y := by
  have hm : (x + y - 2) % 6 = 0 ∨ (x + y - 2) % 6 = 1 ∨ (x + y - 2) % 6 = 2 ∨ (x + y - 2) % 6 = 3 ∨ (x + y - 2) % 6 = 4 ∨ (x + y - 2) % 6 = 5 := by omega
  rcases hm with hm | hm | hm | hm | hm | hm
  · by_cases h3 : 3 ≤ y - x
    · exact kB_0_3 x y ((x + y - 2) / 6) (by omega) h3 hB
    · have hd : y - x = 0 ∨ y - x = 1 ∨ y - x = 2 := by omega
      rcases hd with hd | hd | hd
      · exact kB_0_0 x y ((x + y - 2) / 6) (by omega) hd hB
      · omega
      · exact kB_0_2 x y ((x + y - 2) / 6) (by omega) hd hB
  · by_cases h3 : 3 ≤ y - x
    · exact kB_1_3 x y ((x + y - 2) / 6) (by omega) h3 hB
    · have hd : y - x = 0 ∨ y - x = 1 ∨ y - x = 2 := by omega
      rcases hd with hd | hd | hd
      · omega
      · exact kB_1_1 x y ((x + y - 2) / 6) (by omega) hd hB
      · omega
  · by_cases h3 : 3 ≤ y - x
    · exact kB_2_3 x y ((x + y - 2) / 6) (by omega) h3 hB
    · have hd : y - x = 0 ∨ y - x = 1 ∨ y - x = 2 := by omega
      rcases hd with hd | hd | hd
      · exact kB_2_0 x y ((x + y - 2) / 6) (by omega) hd hB
      · omega
      · exact kB_2_2 x y ((x + y - 2) / 6) (by omega) hd hB
  · by_cases h3 : 3 ≤ y - x
    · exact kB_3_3 x y ((x + y - 2) / 6) (by omega) h3 hB
    · have hd : y - x = 0 ∨ y - x = 1 ∨ y - x = 2 := by omega
      rcases hd with hd | hd | hd
      · omega
      · exact kB_3_1 x y ((x + y - 2) / 6) (by omega) hd hB
      · omega
  · by_cases h3 : 3 ≤ y - x
    · exact kB_4_3 x y ((x + y - 2) / 6) (by omega) h3 hB
    · have hd : y - x = 0 ∨ y - x = 1 ∨ y - x = 2 := by omega
      rcases hd with hd | hd | hd
      · exact kB_4_0 x y ((x + y - 2) / 6) (by omega) hd hB
      · omega
      · exact kB_4_2 x y ((x + y - 2) / 6) (by omega) hd hB
  · by_cases h3 : 3 ≤ y - x
    · exact kB_5_3 x y ((x + y - 2) / 6) (by omega) h3 hB
    · have hd : y - x = 0 ∨ y - x = 1 ∨ y - x = 2 := by omega
      rcases hd with hd | hd | hd
      · omega
      · exact kB_5_1 x y ((x + y - 2) / 6) (by omega) hd hB
      · omega

theorem kc_0_0 (x y : ℤ) (hx : x = 0) (hy : y = 0) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0
    omega
  · show (0 : ℤ) ≤ t + 1 ↔ ((0 : ℤ) ≤ t ∨ (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_1 (x y : ℤ) (hx : x = 0) (hy : y = 1) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (1 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_2 (x y : ℤ) (hx : x = 0) (hy : y = 2) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (2 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (2 : ℤ) = 0
    omega
  · show (2 : ℤ) ≤ t + 1 ↔ ((2 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_3 (x y : ℤ) (hx : x = 0) (hy : y = 3) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (3 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_4 (x y : ℤ) (hx : x = 0) (hy : y = 4) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (2 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (4 : ℤ) = 0
    omega
  · show (2 : ℤ) ≤ t + 1 ↔ ((2 : ℤ) ≤ t ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_5 (x y : ℤ) (hx : x = 0) (hy : y = 5) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (5 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_6 (x y : ℤ) (hx : x = 0) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_7 (x y : ℤ) (hx : x = 0) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_8 (x y : ℤ) (hx : x = 0) (hy : y = 8) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (8 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_9 (x y : ℤ) (hx : x = 0) (hy : y = 9) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (9 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_10 (x y : ℤ) (hx : x = 0) (hy : y = 10) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (8 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (10 : ℤ) = 0
    omega
  · show (8 : ℤ) ≤ t + 1 ↔ ((8 : ℤ) ≤ t ∨ (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_11 (x y : ℤ) (hx : x = 0) (hy : y = 11) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (11 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_12 (x y : ℤ) (hx : x = 0) (hy : y = 12) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (12 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_0_13 (x y : ℤ) (hx : x = 0) (hy : y = 13) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (0 : ℤ) = 0 ∧ (13 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_1 (x y : ℤ) (hx : x = 1) (hy : y = 1) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (2 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (1 : ℤ) = 0
    omega
  · show (2 : ℤ) ≤ t + 1 ↔ ((2 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_2 (x y : ℤ) (hx : x = 1) (hy : y = 2) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (1 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (2 : ℤ) = 0
    omega
  · show (1 : ℤ) ≤ t + 1 ↔ ((1 : ℤ) ≤ t ∨ (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 0 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 0 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_3 (x y : ℤ) (hx : x = 1) (hy : y = 3) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (2 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (3 : ℤ) = 0
    omega
  · show (2 : ℤ) ≤ t + 1 ↔ ((2 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_4 (x y : ℤ) (hx : x = 1) (hy : y = 4) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (4 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_5 (x y : ℤ) (hx : x = 1) (hy : y = 5) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (5 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_6 (x y : ℤ) (hx : x = 1) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (3 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show (3 : ℤ) ≤ t + 1 ↔ ((3 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_7 (x y : ℤ) (hx : x = 1) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_8 (x y : ℤ) (hx : x = 1) (hy : y = 8) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (8 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_9 (x y : ℤ) (hx : x = 1) (hy : y = 9) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (9 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_10 (x y : ℤ) (hx : x = 1) (hy : y = 10) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (5 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (10 : ℤ) = 0
    omega
  · show (5 : ℤ) ≤ t + 1 ↔ ((5 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_11 (x y : ℤ) (hx : x = 1) (hy : y = 11) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (11 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_12 (x y : ℤ) (hx : x = 1) (hy : y = 12) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (7 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (12 : ℤ) = 0
    omega
  · show (7 : ℤ) ≤ t + 1 ↔ ((7 : ℤ) ≤ t ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_13 (x y : ℤ) (hx : x = 1) (hy : y = 13) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (13 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_14 (x y : ℤ) (hx : x = 1) (hy : y = 14) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (7 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (14 : ℤ) = 0
    omega
  · show (7 : ℤ) ≤ t + 1 ↔ ((7 : ℤ) ≤ t ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_1_15 (x y : ℤ) (hx : x = 1) (hy : y = 15) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (8 : ℤ) ≤ 0 ↔ (1 : ℤ) = 0 ∧ (15 : ℤ) = 0
    omega
  · show (8 : ℤ) ≤ t + 1 ↔ ((8 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_2_2 (x y : ℤ) (hx : x = 2) (hy : y = 2) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (2 : ℤ) = 0 ∧ (2 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_2_3 (x y : ℤ) (hx : x = 2) (hy : y = 3) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (2 : ℤ) = 0 ∧ (3 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_2_4 (x y : ℤ) (hx : x = 2) (hy : y = 4) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (2 : ℤ) ≤ 0 ↔ (2 : ℤ) = 0 ∧ (4 : ℤ) = 0
    omega
  · show (2 : ℤ) ≤ t + 1 ↔ ((2 : ℤ) ≤ t ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_2_5 (x y : ℤ) (hx : x = 2) (hy : y = 5) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (2 : ℤ) = 0 ∧ (5 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_2_6 (x y : ℤ) (hx : x = 2) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (2 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_2_7 (x y : ℤ) (hx : x = 2) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (2 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_3_3 (x y : ℤ) (hx : x = 3) (hy : y = 3) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (2 : ℤ) ≤ 0 ↔ (3 : ℤ) = 0 ∧ (3 : ℤ) = 0
    omega
  · show (2 : ℤ) ≤ t + 1 ↔ ((2 : ℤ) ≤ t ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat + (if 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_3_4 (x y : ℤ) (hx : x = 3) (hy : y = 4) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (3 : ℤ) ≤ 0 ↔ (3 : ℤ) = 0 ∧ (4 : ℤ) = 0
    omega
  · show (3 : ℤ) ≤ t + 1 ↔ ((3 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_3_5 (x y : ℤ) (hx : x = 3) (hy : y = 5) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (3 : ℤ) = 0 ∧ (5 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_3_6 (x y : ℤ) (hx : x = 3) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (3 : ℤ) ≤ 0 ↔ (3 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show (3 : ℤ) ≤ t + 1 ↔ ((3 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_3_7 (x y : ℤ) (hx : x = 3) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (3 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_4_4 (x y : ℤ) (hx : x = 4) (hy : y = 4) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (4 : ℤ) = 0 ∧ (4 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_4_5 (x y : ℤ) (hx : x = 4) (hy : y = 5) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (3 : ℤ) ≤ 0 ↔ (4 : ℤ) = 0 ∧ (5 : ℤ) = 0
    omega
  · show (3 : ℤ) ≤ t + 1 ↔ ((3 : ℤ) ≤ t ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat + (if 2 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_4_6 (x y : ℤ) (hx : x = 4) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (4 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_4_7 (x y : ℤ) (hx : x = 4) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (4 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_5_5 (x y : ℤ) (hx : x = 5) (hy : y = 5) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (5 : ℤ) = 0 ∧ (5 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_5_6 (x y : ℤ) (hx : x = 5) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (5 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_5_7 (x y : ℤ) (hx : x = 5) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (5 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_6_6 (x y : ℤ) (hx : x = 6) (hy : y = 6) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (4 : ℤ) ≤ 0 ↔ (6 : ℤ) = 0 ∧ (6 : ℤ) = 0
    omega
  · show (4 : ℤ) ≤ t + 1 ↔ ((4 : ℤ) ≤ t ∨ (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat + (if 3 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_6_7 (x y : ℤ) (hx : x = 6) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (6 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_6_8 (x y : ℤ) (hx : x = 6) (hy : y = 8) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (6 : ℤ) = 0 ∧ (8 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_7_7 (x y : ℤ) (hx : x = 7) (hy : y = 7) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (7 : ℤ) = 0 ∧ (7 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_7_8 (x y : ℤ) (hx : x = 7) (hy : y = 8) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (5 : ℤ) ≤ 0 ↔ (7 : ℤ) = 0 ∧ (8 : ℤ) = 0
    omega
  · show (5 : ℤ) ≤ t + 1 ↔ ((5 : ℤ) ≤ t ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat + (if 4 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_7_9 (x y : ℤ) (hx : x = 7) (hy : y = 9) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (7 : ℤ) = 0 ∧ (9 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_8_9 (x y : ℤ) (hx : x = 8) (hy : y = 9) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (0 + 1 : ℤ) ≤ 0 ↔ (8 : ℤ) = 0 ∧ (9 : ℤ) = 0
    omega
  · show ((t + 1) + 1 : ℤ) ≤ t + 1 ↔ ((t + 1 : ℤ) ≤ t ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 8 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat + (if 6 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_8_10 (x y : ℤ) (hx : x = 8) (hy : y = 10) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (6 : ℤ) ≤ 0 ↔ (8 : ℤ) = 0 ∧ (10 : ℤ) = 0
    omega
  · show (6 : ℤ) ≤ t + 1 ↔ ((6 : ℤ) ≤ t ∨ (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat + (if 5 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem kc_9_11 (x y : ℤ) (hx : x = 9) (hy : y = 11) : kP x y := by
  subst hx hy
  refine ⟨?_, fun t ht => ?_⟩
  · show (8 : ℤ) ≤ 0 ↔ (9 : ℤ) = 0 ∧ (11 : ℤ) = 0
    omega
  · show (8 : ℤ) ≤ t + 1 ↔ ((8 : ℤ) ≤ t ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 1 ∨ (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if 7 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat + (if t + 1 ≤ t then (1 : ℤ) else 0).toNat = 2)
    omega

theorem ksa (y A c b : ℤ) (h : y = A + c) : y + b = A + (c + b) := by omega
theorem ksb (y A c b : ℤ) (h : y = A + c) : y - b = A + (c - b) := by omega
theorem kEv_m8_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-8)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_7_0 w x y (q - 1) (by omega)
theorem kEv_m8_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-8)) (hq : 2 ≤ q) : kW w x y = 4 * q + 0 :=
  kWoA_0_0 w x y q (by omega)
theorem kEv_m8_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-8)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_1_0 w x y q (by omega)
theorem kEv_m8_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-8)) (hq : 2 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_2_0 w x y q (by omega)
theorem kEv_m7_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = 4 * (q - 1) + 3 :=
  kWoA_6_1 w x y (q - 1) (by omega)
theorem kEv_m7_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoA_7_1 w x y (q - 1) (by omega)
theorem kEv_m7_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_0_1 w x y q (by omega)
theorem kEv_m7_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_1_1 w x y q (by omega)
theorem kEv_m7_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = 4 * q + 1 :=
  kWoA_2_1 w x y q (by omega)
theorem kEv_m7_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_3_1 w x y q (by omega)
theorem kEv_m7_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-7)) (hq : 2 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoA_4_1 w x y q (by omega)
theorem kEv_m6_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoA_6_0 w x y (q - 1) (by omega)
theorem kEv_m6_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_7_0 w x y (q - 1) (by omega)
theorem kEv_m6_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = 4 * q + 0 :=
  kWoA_0_0 w x y q (by omega)
theorem kEv_m6_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_1_0 w x y q (by omega)
theorem kEv_m6_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_2_0 w x y q (by omega)
theorem kEv_m6_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_3_0 w x y q (by omega)
theorem kEv_m6_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_4_0 w x y q (by omega)
theorem kEv_m6_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_5_0 w x y q (by omega)
theorem kEv_m6_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_6_0 w x y q (by omega)
theorem kEv_m5_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * (q - 1) + 3 :=
  kWoD_6_1 w x y (q - 1) (by omega)
theorem kEv_m5_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoA_7_1 w x y (q - 1) (by omega)
theorem kEv_m5_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_0_1 w x y q (by omega)
theorem kEv_m5_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_1_1 w x y q (by omega)
theorem kEv_m5_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * q + 1 :=
  kWoA_2_1 w x y q (by omega)
theorem kEv_m5_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_3_1 w x y q (by omega)
theorem kEv_m5_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoA_4_1 w x y q (by omega)
theorem kEv_m5_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_5_1 w x y q (by omega)
theorem kEv_m5_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoA_6_1 w x y q (by omega)
theorem kEv_m5_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_7_1 w x y q (by omega)
theorem kEv_m5_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_0_1 w x y (q + 1) (by omega)
theorem kEv_m4_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoX_6 w x y (by omega)
theorem kEv_m4_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_7_0 w x y (q - 1) (by omega)
theorem kEv_m4_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = 4 * q + 0 :=
  kWoD_0_0 w x y q (by omega)
theorem kEv_m4_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_1_0 w x y q (by omega)
theorem kEv_m4_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_2_0 w x y q (by omega)
theorem kEv_m4_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_3_0 w x y q (by omega)
theorem kEv_m4_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_4_0 w x y q (by omega)
theorem kEv_m4_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_5_0 w x y q (by omega)
theorem kEv_m4_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_6_0 w x y q (by omega)
theorem kEv_m4_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_7_0 w x y q (by omega)
theorem kEv_m4_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + (-4)) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 0 :=
  kWoA_0_0 w x y (q + 1) (by omega)
theorem kEv_m4_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoA_1_0 w x y (q + 1) (by omega)
theorem kEv_m3_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * (q - 1) + 3 :=
  kWoD_6_1 w x y (q - 1) (by omega)
theorem kEv_m3_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoD_7_1 w x y (q - 1) (by omega)
theorem kEv_m3_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_0_1 w x y q (by omega)
theorem kEv_m3_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoD_1_1 w x y q (by omega)
theorem kEv_m3_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * q + 1 :=
  kWoD_2_1 w x y q (by omega)
theorem kEv_m3_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoA_3_1 w x y q (by omega)
theorem kEv_m3_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoA_4_1 w x y q (by omega)
theorem kEv_m3_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_5_1 w x y q (by omega)
theorem kEv_m3_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoA_6_1 w x y q (by omega)
theorem kEv_m3_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_7_1 w x y q (by omega)
theorem kEv_m3_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_0_1 w x y (q + 1) (by omega)
theorem kEv_m3_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + (-3)) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 2 :=
  kWoA_1_1 w x y (q + 1) (by omega)
theorem kEv_m2_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoD_6_0 w x y (q - 1) (by omega)
theorem kEv_m2_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_7_0 w x y (q - 1) (by omega)
theorem kEv_m2_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = 4 * q + 0 :=
  kWoD_0_0 w x y q (by omega)
theorem kEv_m2_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_1_0 w x y q (by omega)
theorem kEv_m2_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoD_2_0 w x y q (by omega)
theorem kEv_m2_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_3_0 w x y q (by omega)
theorem kEv_m2_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoD_4_0 w x y q (by omega)
theorem kEv_m2_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_5_0 w x y q (by omega)
theorem kEv_m2_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_6_0 w x y q (by omega)
theorem kEv_m2_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_7_0 w x y q (by omega)
theorem kEv_m2_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 0 :=
  kWoA_0_0 w x y (q + 1) (by omega)
theorem kEv_m2_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_1_0 w x y (q + 1) (by omega)
theorem kEv_m1_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * (q - 1) + 3 :=
  kWoD_6_1 w x y (q - 1) (by omega)
theorem kEv_m1_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoD_7_1 w x y (q - 1) (by omega)
theorem kEv_m1_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_0_1 w x y q (by omega)
theorem kEv_m1_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoD_1_1 w x y q (by omega)
theorem kEv_m1_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * q + 1 :=
  kWoD_2_1 w x y q (by omega)
theorem kEv_m1_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoD_3_1 w x y q (by omega)
theorem kEv_m1_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoX_4 w x y (by omega)
theorem kEv_m1_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_5_1 w x y q (by omega)
theorem kEv_m1_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoD_6_1 w x y q (by omega)
theorem kEv_m1_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoA_7_1 w x y q (by omega)
theorem kEv_m1_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_0_1 w x y (q + 1) (by omega)
theorem kEv_m1_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 2 :=
  kWoA_1_1 w x y (q + 1) (by omega)
theorem kEv_0_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = 4 * (q - 1) + 4 :=
  kWoD_6_0 w x y (q - 1) (by omega)
theorem kEv_0_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_7_3 w x y (2 * q - 1) (by omega)
theorem kEv_0_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = 4 * q + 0 :=
  kWoD_0_0 w x y q (by omega)
theorem kEv_0_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_1_0 w x y q (by omega)
theorem kEv_0_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoC_2_0 w x y (2 * q) (by omega)
theorem kEv_0_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_3_0 w x y q (by omega)
theorem kEv_0_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoC_4_2 w x y (2 * q) (by omega)
theorem kEv_0_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_5_0 w x y q (by omega)
theorem kEv_0_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoX_6 w x y (by omega)
theorem kEv_0_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_7_0 w x y q (by omega)
theorem kEv_0_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 0 :=
  kWoD_0_0 w x y (q + 1) (by omega)
theorem kEv_0_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoA_1_0 w x y (q + 1) (by omega)
theorem kEv_1_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q - 1) (by omega)
theorem kEv_1_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q - 1) + 2 :=
  kWoB_4 w x y (2 * q - 1) (by omega)
theorem kEv_1_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_0_5 w x y (2 * q - 1) (by omega)
theorem kEv_1_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoD_1_1 w x y q (by omega)
theorem kEv_1_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 1 :=
  kWoC_2_1 w x y (2 * q) (by omega)
theorem kEv_1_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 4 * q + 2 :=
  kWoD_3_1 w x y q (by omega)
theorem kEv_1_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_4_3 w x y (2 * q) (by omega)
theorem kEv_1_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoY w x y q (by omega)
theorem kEv_1_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoD_6_1 w x y q (by omega)
theorem kEv_1_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoD_7_1 w x y q (by omega)
theorem kEv_1_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_0_1 w x y (q + 1) (by omega)
theorem kEv_1_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 2 :=
  kWoD_1_1 w x y (q + 1) (by omega)
theorem kEv_2_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q - 1) + 2 :=
  kWoB_4 w x y (2 * q - 1) (by omega)
theorem kEv_2_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q - 1) (by omega)
theorem kEv_2_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_0 w x y (2 * q) (by omega)
theorem kEv_2_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 1 :=
  kWoB_1 w x y (2 * q) (by omega)
theorem kEv_2_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoC_2_2 w x y (2 * q) (by omega)
theorem kEv_2_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_3_3 w x y (2 * q) (by omega)
theorem kEv_2_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoC_4_4 w x y (2 * q) (by omega)
theorem kEv_2_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_5_5 w x y (2 * q) (by omega)
theorem kEv_2_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoD_6_0 w x y q (by omega)
theorem kEv_2_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_7_0 w x y q (by omega)
theorem kEv_2_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 0 :=
  kWoD_0_0 w x y (q + 1) (by omega)
theorem kEv_2_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_1_0 w x y (q + 1) (by omega)
theorem kEv_3_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + 3) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q - 1) (by omega)
theorem kEv_3_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_0 w x y (2 * q) (by omega)
theorem kEv_3_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 1 :=
  kWoB_1 w x y (2 * q) (by omega)
theorem kEv_3_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_2 w x y (2 * q) (by omega)
theorem kEv_3_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q) (by omega)
theorem kEv_3_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_4 w x y (2 * q) (by omega)
theorem kEv_3_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_4_5 w x y (2 * q) (by omega)
theorem kEv_3_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoC_5_0 w x y (2 * q + 1) (by omega)
theorem kEv_3_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 4 * q + 3 :=
  kWoD_6_1 w x y q (by omega)
theorem kEv_3_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoD_7_1 w x y q (by omega)
theorem kEv_3_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_0_1 w x y (q + 1) (by omega)
theorem kEv_3_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 2 :=
  kWoD_1_1 w x y (q + 1) (by omega)
theorem kEv_4_m2 (w x y q : ℤ) (hy : y = 8 * q + (-2)) (hx : x = 4 * q + 4) (hq : 2 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_0 w x y (2 * q) (by omega)
theorem kEv_4_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + 4) (hq : 2 ≤ q) : kW w x y = 2 * (2 * q) + 1 :=
  kWoB_1 w x y (2 * q) (by omega)
theorem kEv_4_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_2 w x y (2 * q) (by omega)
theorem kEv_4_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q) (by omega)
theorem kEv_4_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_4 w x y (2 * q) (by omega)
theorem kEv_4_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q) (by omega)
theorem kEv_4_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_0 w x y (2 * q + 1) (by omega)
theorem kEv_4_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 1 :=
  kWoB_1 w x y (2 * q + 1) (by omega)
theorem kEv_4_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = 4 * q + 4 :=
  kWoD_6_0 w x y q (by omega)
theorem kEv_4_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_7_3 w x y (2 * q + 1) (by omega)
theorem kEv_4_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 0 :=
  kWoD_0_0 w x y (q + 1) (by omega)
theorem kEv_4_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoD_1_0 w x y (q + 1) (by omega)
theorem kEv_5_m1 (w x y q : ℤ) (hy : y = 8 * q + (-1)) (hx : x = 4 * q + 5) (hq : 2 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_2 w x y (2 * q) (by omega)
theorem kEv_5_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 5) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q) (by omega)
theorem kEv_5_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_4 w x y (2 * q) (by omega)
theorem kEv_5_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q) (by omega)
theorem kEv_5_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_0 w x y (2 * q + 1) (by omega)
theorem kEv_5_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 1 :=
  kWoB_1 w x y (2 * q + 1) (by omega)
theorem kEv_5_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_2 w x y (2 * q + 1) (by omega)
theorem kEv_5_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q + 1) (by omega)
theorem kEv_5_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_4 w x y (2 * q + 1) (by omega)
theorem kEv_5_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoC_0_5 w x y (2 * q + 1) (by omega)
theorem kEv_5_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kW w x y = 4 * (q + 1) + 2 :=
  kWoD_1_1 w x y (q + 1) (by omega)
theorem kEv_6_0 (w x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 6) (hq : 2 ≤ q) : kW w x y = 2 * (2 * q) + 2 :=
  kWoB_4 w x y (2 * q) (by omega)
theorem kEv_6_1 (w x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 6) (hq : 2 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q) (by omega)
theorem kEv_6_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_0 w x y (2 * q + 1) (by omega)
theorem kEv_6_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 1 :=
  kWoB_1 w x y (2 * q + 1) (by omega)
theorem kEv_6_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_2 w x y (2 * q + 1) (by omega)
theorem kEv_6_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q + 1) (by omega)
theorem kEv_6_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_4 w x y (2 * q + 1) (by omega)
theorem kEv_6_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q + 1) (by omega)
theorem kEv_6_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 2 :=
  kWoB_0 w x y (2 * q + 2) (by omega)
theorem kEv_6_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 1 :=
  kWoB_1 w x y (2 * q + 2) (by omega)
theorem kEv_7_2 (w x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 7) (hq : 2 ≤ q) : kW w x y = 2 * (2 * q + 1) + 1 :=
  kWoB_1 w x y (2 * q + 1) (by omega)
theorem kEv_7_3 (w x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_2 w x y (2 * q + 1) (by omega)
theorem kEv_7_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q + 1) (by omega)
theorem kEv_7_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_4 w x y (2 * q + 1) (by omega)
theorem kEv_7_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q + 1) (by omega)
theorem kEv_7_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 2 :=
  kWoB_0 w x y (2 * q + 2) (by omega)
theorem kEv_7_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 1 :=
  kWoB_1 w x y (2 * q + 2) (by omega)
theorem kEv_7_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 2 :=
  kWoB_2 w x y (2 * q + 2) (by omega)
theorem kEv_8_4 (w x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 8) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 1) + 2 :=
  kWoB_4 w x y (2 * q + 1) (by omega)
theorem kEv_8_5 (w x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 8) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_5 w x y (2 * q + 1) (by omega)
theorem kEv_8_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 8) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 2 :=
  kWoB_0 w x y (2 * q + 2) (by omega)
theorem kEv_8_7 (w x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 8) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 1 :=
  kWoB_1 w x y (2 * q + 2) (by omega)
theorem kEv_8_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 8) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 2 :=
  kWoB_2 w x y (2 * q + 2) (by omega)
theorem kEv_8_9 (w x y q : ℤ) (hy : y = 8 * q + 9) (hx : x = 4 * q + 8) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q + 2) (by omega)
theorem kEv_9_6 (w x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 9) (hq : 1 ≤ q) : kW w x y = 2 * (2 * q + 2) + 1 :=
  kWoB_1 w x y (2 * q + 2) (by omega)
theorem kEv_9_8 (w x y q : ℤ) (hy : y = 8 * q + 8) (hx : x = 4 * q + 9) (hq : 1 ≤ q) : kW w x y = w + 1 :=
  kWoB_3 w x y (2 * q + 2) (by omega)

theorem kE_m7_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 4) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m7_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 5) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_5_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_6_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_7_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_4_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_3_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_6_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_7_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_4_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_3_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m7_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_6_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_7_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_8_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_5_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_4_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_7_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_8_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_5_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_4_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m7_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 7) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_7_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_8_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 7 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_9_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 7 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_6_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 7 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_5_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 7 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_8_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 7 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_9_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 7 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_6_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 7 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_5_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 7 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m7 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -7) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_m7_1 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 9 := by omega
      have hx : x = 8 := by omega
      exact kc_8_9 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_m7_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 11 := by omega
      have hx : x = 9 := by omega
      exact kc_9_11 x y hx hy
  · exact kE_m7_5 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m7_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 7 := by omega
      exact kc_7_7 x y hx hy

theorem kE_m6_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 3) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m6_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 4) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m6_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_5_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_6_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_7_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_4_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_3_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_6_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_7_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_4_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_3_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m6_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_6_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_7_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_8_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_5_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_4_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_7_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_8_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_5_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_4_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m6 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -6) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_m6_0 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 8 := by omega
      have hx : x = 7 := by omega
      exact kc_7_8 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_m6_2 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 10 := by omega
      have hx : x = 8 := by omega
      exact kc_8_10 x y hx hy
  · exact kE_m6_4 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m6_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 6 := by omega
      exact kc_6_6 x y hx hy

theorem kE_m5_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 3) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m5_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m5_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_5_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_6_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_7_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_4_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_3_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_6_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_7_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_4_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_3_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m5_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 6) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_6_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_7_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_8_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_5_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_4_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_7_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_8_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_5_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 6 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_4_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 6 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m5 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -5) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_m5_1 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 9 := by omega
      have hx : x = 7 := by omega
      exact kc_7_9 x y hx hy
  · exact kE_m5_3 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m5_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 5 := by omega
      have hx : x = 5 := by omega
      exact kc_5_5 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m5_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 6 := by omega
      exact kc_6_7 x y hx hy

theorem kE_m4_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 2) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m4_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m4_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m4_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_5_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_6_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_7_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_4_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_3_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_6_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_7_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_4_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_3_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m4 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -4) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_m4_0 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 8 := by omega
      have hx : x = 6 := by omega
      exact kc_6_8 x y hx hy
  · exact kE_m4_2 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m4_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 4 := by omega
      have hx : x = 4 := by omega
      exact kc_4_4 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m4_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 5 := by omega
      exact kc_5_6 x y hx hy

theorem kE_m3_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m3_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m3_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m3_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 5) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_5_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_6_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_7_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_4_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_3_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_6_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_7_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_4_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 5 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_3_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 5 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m3 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -3) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_m3_1 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m3_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 3 := by omega
      have hx : x = 3 := by omega
      exact kc_3_3 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m3_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 5 := by omega
      have hx : x = 4 := by omega
      exact kc_4_5 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m3_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 5 := by omega
      exact kc_5_7 x y hx hy

theorem kE_m2_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m2_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m2_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m2_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m2 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -2) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_m2_0 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m2_2 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 2 := by omega
      have hx : x = 2 := by omega
      exact kc_2_2 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m2_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 4 := by omega
      have hx : x = 3 := by omega
      exact kc_3_4 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m2_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 4 := by omega
      exact kc_4_6 x y hx hy

theorem kE_m1_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m1_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m1_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_m1_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 4) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_4_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_5_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_6_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_3_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_2_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_5_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_6_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_3_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 4 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_2_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 4 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_m1 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = -1) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m1_1 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 1 := by omega
      have hx : x = 1 := by omega
      exact kc_1_1 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m1_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 3 := by omega
      have hx : x = 2 := by omega
      exact kc_2_3 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m1_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 5 := by omega
      have hx : x = 3 := by omega
      exact kc_3_5 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_m1_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 4 := by omega
      exact kc_4_7 x y hx hy

theorem kE_0_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_0_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_0_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_0_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_0 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 0) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 1 ≤ y / 8
    · exact kE_0_0 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 0 := by omega
      have hx : x = 0 := by omega
      exact kc_0_0 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_0_2 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 2 := by omega
      have hx : x = 1 := by omega
      exact kc_1_2 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_0_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 4 := by omega
      have hx : x = 2 := by omega
      exact kc_2_4 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_0_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 3 := by omega
      exact kc_3_6 x y hx hy

theorem kE_1_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_1_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_1_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_1_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 3) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_3_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_4_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_5_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_2_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_1_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_4_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_5_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_2_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 3 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_1_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 3 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_1 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 1) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 1 ≤ y / 8
    · exact kE_1_1 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 1 := by omega
      have hx : x = 0 := by omega
      exact kc_0_1 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_1_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 3 := by omega
      have hx : x = 1 := by omega
      exact kc_1_3 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_1_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 5 := by omega
      have hx : x = 2 := by omega
      exact kc_2_5 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_1_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 3 := by omega
      exact kc_3_7 x y hx hy

theorem kE_2_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_2_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_2_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_2_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_2 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 2) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_2_0 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_2_2 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 2 := by omega
      have hx : x = 0 := by omega
      exact kc_0_2 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_2_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 4 := by omega
      have hx : x = 1 := by omega
      exact kc_1_4 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_2_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 2 := by omega
      exact kc_2_6 x y hx hy

theorem kE_3_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_3_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_3_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_3_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 2) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_2_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_3_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_4_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_1_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_0_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_3_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_4_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_1_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 2 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_0_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 2 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_3 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 3) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_3_1 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_3_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 3 := by omega
      have hx : x = 0 := by omega
      exact kc_0_3 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_3_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 5 := by omega
      have hx : x = 1 := by omega
      exact kc_1_5 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_3_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 2 := by omega
      exact kc_2_7 x y hx hy

theorem kE_4_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_4_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_4_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_4_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_4 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 4) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_4_0 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_4_2 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_4_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 4 := by omega
      have hx : x = 0 := by omega
      exact kc_0_4 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_4_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 1 := by omega
      exact kc_1_6 x y hx hy

theorem kE_5_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_5_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_5_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_5_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 1) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_1_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_2_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_3_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_0_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m1_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_2_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_3_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_0_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 1 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m1_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 1 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_5 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 5) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_5_1 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_5_3 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_5_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 5 := by omega
      have hx : x = 0 := by omega
      exact kc_0_5 x y hx hy
  · by_cases hq : 1 ≤ y / 8
    · exact kE_5_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 1 := by omega
      exact kc_1_7 x y hx hy

theorem kE_6_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_6_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_6_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_6_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_6 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 6) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_6_0 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 8 := by omega
      have hx : x = 1 := by omega
      exact kc_1_8 x y hx hy
  · exact kE_6_2 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_6_4 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_6_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 6 := by omega
      have hx : x = 0 := by omega
      exact kc_0_6 x y hx hy

theorem kE_7_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_7_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_7_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_7_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + 0) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_0_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_1_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_2_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m1_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m2_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_1_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_2_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m1_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) 0 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m2_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) 0 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_7 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 7) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_7_1 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 9 := by omega
      have hx : x = 1 := by omega
      exact kc_1_9 x y hx hy
  · exact kE_7_3 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_7_5 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 1 ≤ y / 8
    · exact kE_7_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 7 := by omega
      have hx : x = 0 := by omega
      exact kc_0_7 x y hx hy

theorem kE_8_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m4_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m3_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m2_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m5_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m6_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m3_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m2_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m5_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m6_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_8_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_8_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_8_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_8 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 8) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_8_0 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 8 := by omega
      have hx : x = 0 := by omega
      exact kc_0_8 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_8_2 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 10 := by omega
      have hx : x = 1 := by omega
      exact kc_1_10 x y hx hy
  · exact kE_8_4 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_8_6 x y (y / 8) (by omega) (by omega) (by omega)

theorem kE_9_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m4_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m3_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m2_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m5_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m6_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m3_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m2_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m5_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m6_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_9_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_9_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_9_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-1)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m1_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_0_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_1_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m2_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m3_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_0_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_1_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m2_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) (-1) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m3_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) (-1) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_9 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 9) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · by_cases hq : 2 ≤ y / 8
    · exact kE_9_1 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 9 := by omega
      have hx : x = 0 := by omega
      exact kc_0_9 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_9_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 11 := by omega
      have hx : x = 1 := by omega
      exact kc_1_11 x y hx hy
  · exact kE_9_5 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_9_7 x y (y / 8) (by omega) (by omega) (by omega)

theorem kE_10_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m5_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m4_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m3_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m6_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m7_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m4_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m3_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m6_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m7_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_10_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m4_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m3_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m2_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m5_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m6_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m3_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m2_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m5_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m6_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_10_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_10_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_10 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 10) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_10_0 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 2 ≤ y / 8
    · exact kE_10_2 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 10 := by omega
      have hx : x = 0 := by omega
      exact kc_0_10 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_10_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 12 := by omega
      have hx : x = 1 := by omega
      exact kc_1_12 x y hx hy
  · exact kE_10_6 x y (y / 8) (by omega) (by omega) (by omega)

theorem kE_11_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m5_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m4_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m3_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m6_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m7_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m4_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m3_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m6_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m7_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_11_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m4_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m3_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m2_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m5_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m6_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m3_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m2_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m5_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m6_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_11_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_11_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-2)) (hq : 1 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m2_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m1_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_0_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m3_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m4_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m1_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_0_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m3_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) (-2) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m4_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) (-2) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_11 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 11) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_11_1 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 2 ≤ y / 8
    · exact kE_11_3 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 11 := by omega
      have hx : x = 0 := by omega
      exact kc_0_11 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_11_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 13 := by omega
      have hx : x = 1 := by omega
      exact kc_1_13 x y hx hy
  · exact kE_11_7 x y (y / 8) (by omega) (by omega) (by omega)

theorem kE_12_0 (x y q : ℤ) (hy : y = 8 * q + 0) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m6_0 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m5_2 w (x + 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksa x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m4_1 w (x + 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksa x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m7_2 w (x - 1) (y + 2) q (ksa y (8 * q) 0 2 hy) (ksb x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m8_1 w (x - 2) (y + 1) q (ksa y (8 * q) 0 1 hy) (ksb x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m5_m2 w (x + 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksa x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m4_m1 w (x + 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksa x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m7_m2 w (x - 1) (y - 2) q (ksb y (8 * q) 0 2 hy) (ksb x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m8_m1 w (x - 2) (y - 1) q (ksb y (8 * q) 0 1 hy) (ksb x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_12_2 (x y q : ℤ) (hy : y = 8 * q + 2) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m5_2 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m4_4 w (x + 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m3_3 w (x + 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m6_4 w (x - 1) (y + 2) q (ksa y (8 * q) 2 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m7_3 w (x - 2) (y + 1) q (ksa y (8 * q) 2 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m4_0 w (x + 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m3_1 w (x + 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m6_0 w (x - 1) (y - 2) q (ksb y (8 * q) 2 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m7_1 w (x - 2) (y - 1) q (ksb y (8 * q) 2 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_12_4 (x y q : ℤ) (hy : y = 8 * q + 4) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m4_4 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m3_6 w (x + 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m2_5 w (x + 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m5_6 w (x - 1) (y + 2) q (ksa y (8 * q) 4 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m6_5 w (x - 2) (y + 1) q (ksa y (8 * q) 4 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m3_2 w (x + 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m2_3 w (x + 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m5_2 w (x - 1) (y - 2) q (ksb y (8 * q) 4 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m6_3 w (x - 2) (y - 1) q (ksb y (8 * q) 4 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_12_6 (x y q : ℤ) (hy : y = 8 * q + 6) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_6 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_8 w (x + 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_7 w (x + 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_8 w (x - 1) (y + 2) q (ksa y (8 * q) 6 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_7 w (x - 2) (y + 1) q (ksa y (8 * q) 6 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_4 w (x + 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_5 w (x + 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_4 w (x - 1) (y - 2) q (ksb y (8 * q) 6 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_5 w (x - 2) (y - 1) q (ksb y (8 * q) 6 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_12 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 12) : kP x y := by
  have hr : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_12_0 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_12_2 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 2 ≤ y / 8
    · exact kE_12_4 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 12 := by omega
      have hx : x = 0 := by omega
      exact kc_0_12 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_12_6 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 14 := by omega
      have hx : x = 1 := by omega
      exact kc_1_14 x y hx hy

theorem kE_13_1 (x y q : ℤ) (hy : y = 8 * q + 1) (hx : x = 4 * q + (-6)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m6_1 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m5_3 w (x + 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksa x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m4_2 w (x + 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksa x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m7_3 w (x - 1) (y + 2) q (ksa y (8 * q) 1 2 hy) (ksb x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m8_2 w (x - 2) (y + 1) q (ksa y (8 * q) 1 1 hy) (ksb x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m5_m1 w (x + 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksa x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m4_0 w (x + 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksa x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m7_m1 w (x - 1) (y - 2) q (ksb y (8 * q) 1 2 hy) (ksb x (4 * q) (-6) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m8_0 w (x - 2) (y - 1) q (ksb y (8 * q) 1 1 hy) (ksb x (4 * q) (-6) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_13_3 (x y q : ℤ) (hy : y = 8 * q + 3) (hx : x = 4 * q + (-5)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m5_3 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m4_5 w (x + 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m3_4 w (x + 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m6_5 w (x - 1) (y + 2) q (ksa y (8 * q) 3 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m7_4 w (x - 2) (y + 1) q (ksa y (8 * q) 3 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m4_1 w (x + 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksa x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m3_2 w (x + 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksa x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m6_1 w (x - 1) (y - 2) q (ksb y (8 * q) 3 2 hy) (ksb x (4 * q) (-5) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m7_2 w (x - 2) (y - 1) q (ksb y (8 * q) 3 1 hy) (ksb x (4 * q) (-5) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_13_5 (x y q : ℤ) (hy : y = 8 * q + 5) (hx : x = 4 * q + (-4)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m4_5 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m3_7 w (x + 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m2_6 w (x + 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m5_7 w (x - 1) (y + 2) q (ksa y (8 * q) 5 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m6_6 w (x - 2) (y + 1) q (ksa y (8 * q) 5 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m3_3 w (x + 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksa x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m2_4 w (x + 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksa x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m5_3 w (x - 1) (y - 2) q (ksb y (8 * q) 5 2 hy) (ksb x (4 * q) (-4) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m6_4 w (x - 2) (y - 1) q (ksb y (8 * q) 5 1 hy) (ksb x (4 * q) (-4) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kE_13_7 (x y q : ℤ) (hy : y = 8 * q + 7) (hx : x = 4 * q + (-3)) (hq : 2 ≤ q) : kP x y := by
  have hc : ∀ w : ℤ, kW w x y = _ := fun w => kEv_m3_7 w x y q hy hx (Int.le_trans (by decide) hq)
  have h1 : ∀ w : ℤ, kW w (x + 1) (y + 2) = _ := fun w => kEv_m2_9 w (x + 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h2 : ∀ w : ℤ, kW w (x + 2) (y + 1) = _ := fun w => kEv_m1_8 w (x + 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h3 : ∀ w : ℤ, kW w (x - 1) (y + 2) = _ := fun w => kEv_m4_9 w (x - 1) (y + 2) q (ksa y (8 * q) 7 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h4 : ∀ w : ℤ, kW w (x - 2) (y + 1) = _ := fun w => kEv_m5_8 w (x - 2) (y + 1) q (ksa y (8 * q) 7 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h5 : ∀ w : ℤ, kW w (x + 1) (y - 2) = _ := fun w => kEv_m2_5 w (x + 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksa x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h6 : ∀ w : ℤ, kW w (x + 2) (y - 1) = _ := fun w => kEv_m1_6 w (x + 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksa x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  have h7 : ∀ w : ℤ, kW w (x - 1) (y - 2) = _ := fun w => kEv_m4_5 w (x - 1) (y - 2) q (ksb y (8 * q) 7 2 hy) (ksb x (4 * q) (-3) 1 hx) (Int.le_trans (by decide) hq)
  have h8 : ∀ w : ℤ, kW w (x - 2) (y - 1) = _ := fun w => kEv_m5_6 w (x - 2) (y - 1) q (ksb y (8 * q) 7 1 hy) (ksb x (4 * q) (-3) 2 hx) (Int.le_trans (by decide) hq)
  refine ⟨by rw [hc]; omega, fun t ht => ?_⟩
  simp only [kStep, knb, hc, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

theorem kOctE_13 (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) (he : y - 2 * x = 13) : kP x y := by
  have hr : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr
  · exact kE_13_1 x y (y / 8) (by omega) (by omega) (by omega)
  · exact kE_13_3 x y (y / 8) (by omega) (by omega) (by omega)
  · by_cases hq : 2 ≤ y / 8
    · exact kE_13_5 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 13 := by omega
      have hx : x = 0 := by omega
      exact kc_0_13 x y hx hy
  · by_cases hq : 2 ≤ y / 8
    · exact kE_13_7 x y (y / 8) (by omega) (by omega) hq
    · have hy : y = 15 := by omega
      have hx : x = 1 := by omega
      exact kc_1_15 x y hx hy

theorem kOct (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ y) : kP x y := by
  by_cases hA : 14 ≤ y - 2 * x
  · exact kOctA x y h0 hA
  by_cases hB : y - 2 * x ≤ -8
  · exact kOctB x y h1 hB
  have he : y - 2 * x = -7 ∨ y - 2 * x = -6 ∨ y - 2 * x = -5 ∨ y - 2 * x = -4 ∨ y - 2 * x = -3 ∨ y - 2 * x = -2 ∨ y - 2 * x = -1 ∨ y - 2 * x = 0 ∨ y - 2 * x = 1 ∨ y - 2 * x = 2 ∨ y - 2 * x = 3 ∨ y - 2 * x = 4 ∨ y - 2 * x = 5 ∨ y - 2 * x = 6 ∨ y - 2 * x = 7 ∨ y - 2 * x = 8 ∨ y - 2 * x = 9 ∨ y - 2 * x = 10 ∨ y - 2 * x = 11 ∨ y - 2 * x = 12 ∨ y - 2 * x = 13 := by omega
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact kOctE_m7 x y h0 h1 he
  · exact kOctE_m6 x y h0 h1 he
  · exact kOctE_m5 x y h0 h1 he
  · exact kOctE_m4 x y h0 h1 he
  · exact kOctE_m3 x y h0 h1 he
  · exact kOctE_m2 x y h0 h1 he
  · exact kOctE_m1 x y h0 h1 he
  · exact kOctE_0 x y h0 h1 he
  · exact kOctE_1 x y h0 h1 he
  · exact kOctE_2 x y h0 h1 he
  · exact kOctE_3 x y h0 h1 he
  · exact kOctE_4 x y h0 h1 he
  · exact kOctE_5 x y h0 h1 he
  · exact kOctE_6 x y h0 h1 he
  · exact kOctE_7 x y h0 h1 he
  · exact kOctE_8 x y h0 h1 he
  · exact kOctE_9 x y h0 h1 he
  · exact kOctE_10 x y h0 h1 he
  · exact kOctE_11 x y h0 h1 he
  · exact kOctE_12 x y h0 h1 he
  · exact kOctE_13 x y h0 h1 he

theorem kab_neg (x : ℤ) : kab (-x) = kab x := by unfold kab; omega

theorem kW_negx (t x y : ℤ) : kW t (-x) y = kW t x y := by unfold kW; rw [kab_neg]

theorem kW_negy (t x y : ℤ) : kW t x (-y) = kW t x y := by unfold kW; rw [kab_neg]

theorem kW_swap (t x y : ℤ) : kW t y x = kW t x y := by
  unfold kW
  by_cases h : kab x ≤ kab y
  · by_cases h' : kab y ≤ kab x
    · rw [le_antisymm h h']
    · rw [if_pos h, if_neg h']
  · rw [if_neg h, if_pos (by omega)]

theorem knb_negx (t x y : ℤ) : knb t (-x) y = knb t x y := by
  unfold knb
  rw [show -x + 1 = -(x - 1) by ring, show -x + 2 = -(x - 2) by ring, show -x - 1 = -(x + 1) by ring,
    show -x - 2 = -(x + 2) by ring]
  simp only [kW_negx]
  omega

theorem knb_negy (t x y : ℤ) : knb t x (-y) = knb t x y := by
  unfold knb
  rw [show -y + 1 = -(y - 1) by ring, show -y + 2 = -(y - 2) by ring, show -y - 1 = -(y + 1) by ring,
    show -y - 2 = -(y + 2) by ring]
  simp only [kW_negy]
  omega

theorem knb_swap (t x y : ℤ) : knb t y x = knb t x y := by
  unfold knb
  rw [kW_swap t (x + 2) (y + 1), kW_swap t (x + 1) (y + 2), kW_swap t (x + 2) (y - 1), kW_swap t (x + 1) (y - 2),
    kW_swap t (x - 2) (y + 1), kW_swap t (x - 1) (y + 2), kW_swap t (x - 2) (y - 1), kW_swap t (x - 1) (y - 2)]
  omega

theorem kP_negx (x y : ℤ) (h : kP (-x) y) : kP x y := by
  obtain ⟨hb, hs⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · rw [kW_negx] at hb; rw [hb]; omega
  · have h2 := hs t ht
    unfold kStep at h2 ⊢
    rw [knb_negx, kW_negx, kW_negx] at h2
    exact h2

theorem kP_negy (x y : ℤ) (h : kP x (-y)) : kP x y := by
  obtain ⟨hb, hs⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · rw [kW_negy] at hb; rw [hb]; omega
  · have h2 := hs t ht
    unfold kStep at h2 ⊢
    rw [knb_negy, kW_negy, kW_negy] at h2
    exact h2

theorem kP_swap (x y : ℤ) (h : kP y x) : kP x y := by
  obtain ⟨hb, hs⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · rw [kW_swap] at hb; rw [hb]; omega
  · have h2 := hs t ht
    unfold kStep at h2 ⊢
    rw [knb_swap, kW_swap (t + 1), kW_swap t] at h2
    exact h2

theorem kAll (x y : ℤ) : kP x y := by
  have q1 : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → kP x y := fun x y hx hy => by
    by_cases h : x ≤ y
    · exact kOct x y hx h
    · exact kP_swap x y (kOct y x hy (by omega))
  have q2 : ∀ x y : ℤ, 0 ≤ y → kP x y := fun x y hy => by
    by_cases h : 0 ≤ x
    · exact q1 x y h hy
    · exact kP_negx x y (q1 (-x) y (by omega) hy)
  by_cases h : 0 ≤ y
  · exact q2 x y h
  · exact kP_negy x y (q2 x (-y) (by omega))

theorem kbt (p : Prop) [Decidable p] : (decide p).toNat = (if p then (1 : ℤ) else 0).toNat := by
  by_cases h : p <;> simp [h]

theorem kfin (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (h : A ↔ B ∨ C) :
    decide A = (decide B || decide C) := by
  by_cases hb : B <;> by_cases hc : C <;> simp [hb, hc, h]

theorem on_kW (t : ℕ) : ∀ x y : ℤ, on t x y = decide (kW (t : ℤ) x y ≤ (t : ℤ)) := by
  induction t with
  | zero =>
    intro x y
    have h := (kAll x y).1
    simp only [on, Nat.cast_zero]
    exact (decide_eq_decide.mpr h).symm
  | succ t ih0 =>
    intro x y
    have ih : on t = fun x y => decide (kW (t : ℤ) x y ≤ (t : ℤ)) := by funext a b; exact ih0 a b
    have h := (kAll x y).2 (t : ℤ) (by omega)
    unfold kStep knb at h
    simp only [on, nb, ih, kbt, Nat.cast_add, Nat.cast_one]
    exact (kfin _ _ _ h).symm

theorem kcnt (t : ℕ) : cnt t = ((Finset.range (4 * t + 1) ×ˢ Finset.range (4 * t + 1)).filter fun p : ℕ × ℕ =>
    kW (t : ℤ) ((p.1 : ℤ) - 2 * t) ((p.2 : ℤ) - 2 * t) ≤ (t : ℤ)).card := by
  unfold cnt
  simp only [on_kW, decide_eq_true_eq]

theorem kc0 : cnt 0 = 1 := by
  rw [kcnt]; decide +kernel
theorem kc1 : cnt 1 = 9 := by
  rw [kcnt]; decide +kernel
theorem kc2 : cnt 2 = 41 := by
  rw [kcnt]; decide +kernel
theorem kc3 : cnt 3 = 73 := by
  rw [kcnt]; decide +kernel
theorem kc4 : cnt 4 = 145 := by
  rw [kcnt]; decide +kernel
theorem kc5 : cnt 5 = 185 := by
  rw [kcnt]; decide +kernel
theorem kc6 : cnt 6 = 321 := by
  rw [kcnt]; decide +kernel
theorem kc7 : cnt 7 = 385 := by
  rw [kcnt]; decide +kernel
theorem kc8 : cnt 8 = 577 := by
  rw [kcnt]; decide +kernel
theorem kc9 : cnt 9 = 649 := by
  rw [kcnt]; decide +kernel
theorem kc10 : cnt 10 = 881 := by
  rw [kcnt]; decide +kernel
theorem kc11 : cnt 11 = 993 := by
  rw [kcnt]; decide +kernel
theorem kc12 : cnt 12 = 1297 := by
  rw [kcnt]; decide +kernel
theorem kc13 : cnt 13 = 1401 := by
  rw [kcnt]; decide +kernel
theorem kc14 : cnt 14 = 1729 := by
  rw [kcnt]; decide +kernel
theorem kc15 : cnt 15 = 1889 := by
  rw [kcnt]; decide +kernel
theorem kc16 : cnt 16 = 2305 := by
  rw [kcnt]; decide +kernel
theorem kc17 : cnt 17 = 2441 := by
  rw [kcnt]; decide +kernel
def ka1 (x y : ℤ) : ℤ := if 0 ≤ x then (if kab x ≤ kab y then x + 4 else x + 8) else (if kab x ≤ kab y then x - 4 else x - 8)
def ka2 (x y : ℤ) : ℤ := if 0 ≤ y then (if kab x ≤ kab y then y + 8 else y + 4) else (if kab x ≤ kab y then y - 8 else y - 4)
def kai1 (x y : ℤ) : ℤ := if 0 ≤ x then (if kab x ≤ kab y then x - 4 else x - 8) else (if kab x ≤ kab y then x + 4 else x + 8)
def kai2 (x y : ℤ) : ℤ := if 0 ≤ y then (if kab x ≤ kab y then y - 8 else y - 4) else (if kab x ≤ kab y then y + 8 else y + 4)
def kb1 (x y : ℤ) : ℤ := if kab x ≤ kab y then (if -4 ≤ x ∧ x ≤ 3 then x else (if 0 ≤ x then x + 6 else x - 6)) else (if -4 ≤ y ∧ y ≤ 3 then (if 0 ≤ x then x + 8 else x - 8) else (if 0 ≤ x then x + 6 else x - 6))
def kb2 (x y : ℤ) : ℤ := if kab x ≤ kab y then (if -4 ≤ x ∧ x ≤ 3 then (if 0 ≤ y then y + 8 else y - 8) else (if 0 ≤ y then y + 6 else y - 6)) else (if -4 ≤ y ∧ y ≤ 3 then y else (if 0 ≤ y then y + 6 else y - 6))
def kbi1 (x y : ℤ) : ℤ := if kab x ≤ kab y then (if -4 ≤ x ∧ x ≤ 3 then x else (if 0 ≤ x then x - 6 else x + 6)) else (if -4 ≤ y ∧ y ≤ 3 then (if 0 ≤ x then x - 8 else x + 8) else (if 0 ≤ x then x - 6 else x + 6))
def kbi2 (x y : ℤ) : ℤ := if kab x ≤ kab y then (if -4 ≤ x ∧ x ≤ 3 then (if 0 ≤ y then y - 8 else y + 8) else (if 0 ≤ y then y - 6 else y + 6)) else (if -4 ≤ y ∧ y ≤ 3 then y else (if 0 ≤ y then y - 6 else y + 6))
def kZ (x y : ℤ) : Prop := kab x ≤ 5 ∧ kab y ≤ 5
def kZ2 (x y : ℤ) : Prop := kab x ≤ 16 ∧ kab y ≤ 16
def kE1 (x y : ℤ) : Prop := ¬ kZ (kai1 x y) (kai2 x y) ∧ ka1 (kai1 x y) (kai2 x y) = x ∧ ka2 (kai1 x y) (kai2 x y) = y
def kE2 (x y : ℤ) : Prop := (¬ kE1 (kbi1 x y) (kbi2 x y) ∧ ¬ kZ2 (kbi1 x y) (kbi2 x y)) ∧ kb1 (kbi1 x y) (kbi2 x y) = x ∧ kb2 (kbi1 x y) (kbi2 x y) = y
instance (x y : ℤ) : Decidable (kZ x y) := inferInstanceAs (Decidable (kab x ≤ 5 ∧ kab y ≤ 5))
instance (x y : ℤ) : Decidable (kZ2 x y) := inferInstanceAs (Decidable (kab x ≤ 16 ∧ kab y ≤ 16))
instance (x y : ℤ) : Decidable (kE1 x y) := inferInstanceAs (Decidable (¬ kZ (kai1 x y) (kai2 x y) ∧ ka1 (kai1 x y) (kai2 x y) = x ∧ ka2 (kai1 x y) (kai2 x y) = y))
instance (x y : ℤ) : Decidable (kE2 x y) := inferInstanceAs (Decidable ((¬ kE1 (kbi1 x y) (kbi2 x y) ∧ ¬ kZ2 (kbi1 x y) (kbi2 x y)) ∧ kb1 (kbi1 x y) (kbi2 x y) = x ∧ kb2 (kbi1 x y) (kbi2 x y) = y))

noncomputable def kB (M : ℤ) : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
noncomputable def kS (M : ℤ) (P : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] : ℕ := ((kB M).filter (fun p : ℤ × ℤ => P p.1 p.2)).card

theorem ksuppV_s (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (cs : b ≤ 5) : kV s a b ≤ s → b ≤ 2 * s := by
  unfold kV
  simp only [if_pos cs]
  all_goals omega
theorem ksuppV_b (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (ce : b - 2 * a ≤ -3) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVhi s a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega)]
  all_goals omega
theorem ksuppV_a_0 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 0) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_0 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_0 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 0) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_0 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_1 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 1) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_1 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_1 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 1) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_1 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_2 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 2) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_2 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_2 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 2) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_2 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_3 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 3) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_3 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_3 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 3) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_3 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_4 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 4) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_4 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_4 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 4) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_4 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_5 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 5) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_5 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_5 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 5) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_5 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_6 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 6) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_6 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_6 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 6) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_6 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_a_7 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 7) (c9 : 9 ≤ b - 2 * a) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVar_7 s a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV_c_7 (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (c6 : 6 ≤ b) (cr : b % 8 = 7) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV s a b ≤ s → b ≤ 2 * s := by
  rw [kVbr_7 s a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem ksuppV (s a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) : kV s a b ≤ s → b ≤ 2 * s := by
  by_cases c6 : 6 ≤ b
  swap
  · exact ksuppV_s s a b h0 h1 (by omega)
  by_cases ce : b - 2 * a ≤ -3
  · exact ksuppV_b s a b h0 h1 c6 ce
  have hr : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨ b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
  by_cases c9 : 9 ≤ b - 2 * a
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact ksuppV_a_0 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_1 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_2 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_3 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_4 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_5 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_6 s a b h0 h1 c6 hr c9
    · exact ksuppV_a_7 s a b h0 h1 c6 hr c9
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact ksuppV_c_0 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_1 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_2 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_3 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_4 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_5 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_6 s a b h0 h1 c6 hr (by omega) (by omega)
    · exact ksuppV_c_7 s a b h0 h1 c6 hr (by omega) (by omega)
theorem ksupp (s x y : ℤ) (h : kW s x y ≤ s) : -(2 * s) ≤ x ∧ x ≤ 2 * s ∧ -(2 * s) ≤ y ∧ y ≤ 2 * s := by
  have hx : 0 ≤ kab x := by unfold kab; omega
  have hy : 0 ≤ kab y := by unfold kab; omega
  unfold kW at h
  by_cases hc : kab x ≤ kab y
  · rw [if_pos hc] at h
    have h2 := ksuppV s _ _ hx hc h
    unfold kab at hc h2; omega
  · rw [if_neg hc] at h
    have h2 := ksuppV s _ _ hy (by omega) h
    unfold kab at hc h2; omega
theorem kV4_b (w a b : ℤ) (hb : 6 ≤ b) (ce : b - 2 * a ≤ -3) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVhi w a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega), kVhi (w + 4) (a + 4) (b + 8) (by omega), if_pos (show (b + 8) - 2 * (a + 4) ≤ -3 by omega)]
  all_goals omega
theorem kV4_a_0 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 0) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_0 w a b (by omega) (by omega) (by omega), kVar_0 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_0 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 0) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_0 w a b (by omega) (by omega) (by omega) (by omega), kVbr_0 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_1 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 1) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_1 w a b (by omega) (by omega) (by omega), kVar_1 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_1 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 1) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_1 w a b (by omega) (by omega) (by omega) (by omega), kVbr_1 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_2 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 2) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_2 w a b (by omega) (by omega) (by omega), kVar_2 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_2 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 2) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_2 w a b (by omega) (by omega) (by omega) (by omega), kVbr_2 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_3 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 3) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_3 w a b (by omega) (by omega) (by omega), kVar_3 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_3 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 3) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_3 w a b (by omega) (by omega) (by omega) (by omega), kVbr_3 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_4 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 4) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_4 w a b (by omega) (by omega) (by omega), kVar_4 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_4 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 4) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_4 w a b (by omega) (by omega) (by omega) (by omega), kVbr_4 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_5 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 5) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_5 w a b (by omega) (by omega) (by omega), kVar_5 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_5 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 5) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_5 w a b (by omega) (by omega) (by omega) (by omega), kVbr_5 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_6 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 6) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_6 w a b (by omega) (by omega) (by omega), kVar_6 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_6 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 6) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_6 w a b (by omega) (by omega) (by omega) (by omega), kVbr_6 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_a_7 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 7) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVar_7 w a b (by omega) (by omega) (by omega), kVar_7 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4_c_7 (w a b : ℤ) (hb : 6 ≤ b) (cr : b % 8 = 7) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  rw [kVbr_7 w a b (by omega) (by omega) (by omega) (by omega), kVbr_7 (w + 4) (a + 4) (b + 8) (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV4 (w a b : ℤ) (hb : 6 ≤ b) : kV (w + 4) (a + 4) (b + 8) = kV w a b + 4 := by
  by_cases ce : b - 2 * a ≤ -3
  · exact kV4_b w a b hb ce
  have hr : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨ b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
  by_cases c9 : 9 ≤ b - 2 * a
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact kV4_a_0 w a b hb hr c9
    · exact kV4_a_1 w a b hb hr c9
    · exact kV4_a_2 w a b hb hr c9
    · exact kV4_a_3 w a b hb hr c9
    · exact kV4_a_4 w a b hb hr c9
    · exact kV4_a_5 w a b hb hr c9
    · exact kV4_a_6 w a b hb hr c9
    · exact kV4_a_7 w a b hb hr c9
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact kV4_c_0 w a b hb hr (by omega) (by omega)
    · exact kV4_c_1 w a b hb hr (by omega) (by omega)
    · exact kV4_c_2 w a b hb hr (by omega) (by omega)
    · exact kV4_c_3 w a b hb hr (by omega) (by omega)
    · exact kV4_c_4 w a b hb hr (by omega) (by omega)
    · exact kV4_c_5 w a b hb hr (by omega) (by omega)
    · exact kV4_c_6 w a b hb hr (by omega) (by omega)
    · exact kV4_c_7 w a b hb hr (by omega) (by omega)
theorem kV8_a_0 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 0) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_0 w a b (by omega) (by omega) (by omega), kVar_0 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_1 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 1) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_1 w a b (by omega) (by omega) (by omega), kVar_1 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_2 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 2) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_2 w a b (by omega) (by omega) (by omega), kVar_2 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_3 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 3) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_3 w a b (by omega) (by omega) (by omega), kVar_3 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_4 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 4) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_4 w a b (by omega) (by omega) (by omega), kVar_4 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_5 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 5) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_5 w a b (by omega) (by omega) (by omega), kVar_5 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_6 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 6) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_6 w a b (by omega) (by omega) (by omega), kVar_6 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8_a_7 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) (cr : b % 8 = 7) (c9 : 9 ≤ b - 2 * a) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  rw [kVar_7 w a b (by omega) (by omega) (by omega), kVar_7 (w + 4) a (b + 8) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kV8 (w a b : ℤ) (h : 9 ≤ b - 2 * a) (hb : 6 ≤ b) : kV (w + 4) a (b + 8) = kV w a b + 4 := by
  have hr : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨ b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact kV8_a_0 w a b h hb hr (by omega)
  · exact kV8_a_1 w a b h hb hr (by omega)
  · exact kV8_a_2 w a b h hb hr (by omega)
  · exact kV8_a_3 w a b h hb hr (by omega)
  · exact kV8_a_4 w a b h hb hr (by omega)
  · exact kV8_a_5 w a b h hb hr (by omega)
  · exact kV8_a_6 w a b h hb hr (by omega)
  · exact kV8_a_7 w a b h hb hr (by omega)
theorem kV6 (w a b : ℤ) (h : b - 2 * a ≤ -3) (hb : 6 ≤ b) : kV (w + 4) (a + 6) (b + 6) = kV w a b + 4 := by
  rw [kVhi w a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega), kVhi (w + 4) (a + 6) (b + 6) (by omega), if_pos (show (b + 6) - 2 * (a + 6) ≤ -3 by omega)]
  all_goals omega
theorem kSV18_s (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (cs : b ≤ 5) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  unfold kV
  simp only [if_pos cs]
  all_goals omega
theorem kSV18_b (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (ce : b - 2 * a ≤ -3) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVhi u a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega), kVhi 18 a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega)]
  all_goals omega
theorem kSV18_a_0 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 0) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_0 u a b (by omega) (by omega) (by omega), kVar_0 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_0 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 0) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_0 u a b (by omega) (by omega) (by omega) (by omega), kVbr_0 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_1 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 1) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_1 u a b (by omega) (by omega) (by omega), kVar_1 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_1 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 1) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_1 u a b (by omega) (by omega) (by omega) (by omega), kVbr_1 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_2 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 2) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_2 u a b (by omega) (by omega) (by omega), kVar_2 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_2 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 2) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_2 u a b (by omega) (by omega) (by omega) (by omega), kVbr_2 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_3 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 3) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_3 u a b (by omega) (by omega) (by omega), kVar_3 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_3 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 3) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_3 u a b (by omega) (by omega) (by omega) (by omega), kVbr_3 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_4 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 4) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_4 u a b (by omega) (by omega) (by omega), kVar_4 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_4 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 4) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_4 u a b (by omega) (by omega) (by omega) (by omega), kVbr_4 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_5 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 5) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_5 u a b (by omega) (by omega) (by omega), kVar_5 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_5 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 5) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_5 u a b (by omega) (by omega) (by omega) (by omega), kVbr_5 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_6 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 6) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_6 u a b (by omega) (by omega) (by omega), kVar_6 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_6 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 6) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_6 u a b (by omega) (by omega) (by omega) (by omega), kVbr_6 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_a_7 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 7) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVar_7 u a b (by omega) (by omega) (by omega), kVar_7 18 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18_c_7 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) (c6 : 6 ≤ b) (cr : b % 8 = 7) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  rw [kVbr_7 u a b (by omega) (by omega) (by omega) (by omega), kVbr_7 18 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV18 (u a b : ℤ) (hu : 18 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 24) : kV u a b ≤ u ↔ kV 18 a b ≤ 18 := by
  by_cases c6 : 6 ≤ b
  swap
  · exact kSV18_s u a b hu h0 h1 hb (by omega)
  by_cases ce : b - 2 * a ≤ -3
  · exact kSV18_b u a b hu h0 h1 hb c6 ce
  have hr : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨ b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
  by_cases c9 : 9 ≤ b - 2 * a
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact kSV18_a_0 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_1 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_2 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_3 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_4 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_5 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_6 u a b hu h0 h1 hb c6 hr c9
    · exact kSV18_a_7 u a b hu h0 h1 hb c6 hr c9
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact kSV18_c_0 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_1 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_2 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_3 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_4 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_5 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_6 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV18_c_7 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
theorem kSW18 (u x y : ℤ) (hu : 18 ≤ u) (hb : -24 ≤ x ∧ x ≤ 24 ∧ -24 ≤ y ∧ y ≤ 24) : kW u x y ≤ u ↔ kW 18 x y ≤ 18 := by
  have hx : 0 ≤ kab x ∧ kab x ≤ 24 := by unfold kab; omega
  have hy : 0 ≤ kab y ∧ kab y ≤ 24 := by unfold kab; omega
  unfold kW
  by_cases ho : kab x ≤ kab y
  · rw [if_pos ho, if_pos ho]; exact kSV18 u _ _ hu (by omega) ho (by omega)
  · rw [if_neg ho, if_neg ho]; exact kSV18 u _ _ hu (by omega) (by omega) (by omega)
theorem kSV12_s (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (cs : b ≤ 5) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  unfold kV
  simp only [if_pos cs]
  all_goals omega
theorem kSV12_b (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (ce : b - 2 * a ≤ -3) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVhi u a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega), kVhi 12 a b (by omega), if_pos (show b - 2 * a ≤ -3 by omega)]
  all_goals omega
theorem kSV12_a_0 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 0) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_0 u a b (by omega) (by omega) (by omega), kVar_0 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_0 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 0) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_0 u a b (by omega) (by omega) (by omega) (by omega), kVbr_0 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_1 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 1) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_1 u a b (by omega) (by omega) (by omega), kVar_1 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_1 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 1) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_1 u a b (by omega) (by omega) (by omega) (by omega), kVbr_1 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_2 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 2) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_2 u a b (by omega) (by omega) (by omega), kVar_2 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_2 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 2) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_2 u a b (by omega) (by omega) (by omega) (by omega), kVbr_2 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_3 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 3) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_3 u a b (by omega) (by omega) (by omega), kVar_3 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_3 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 3) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_3 u a b (by omega) (by omega) (by omega) (by omega), kVbr_3 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_4 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 4) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_4 u a b (by omega) (by omega) (by omega), kVar_4 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_4 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 4) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_4 u a b (by omega) (by omega) (by omega) (by omega), kVbr_4 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_5 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 5) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_5 u a b (by omega) (by omega) (by omega), kVar_5 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_5 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 5) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_5 u a b (by omega) (by omega) (by omega) (by omega), kVbr_5 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_6 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 6) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_6 u a b (by omega) (by omega) (by omega), kVar_6 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_6 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 6) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_6 u a b (by omega) (by omega) (by omega) (by omega), kVbr_6 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_a_7 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 7) (c9 : 9 ≤ b - 2 * a) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVar_7 u a b (by omega) (by omega) (by omega), kVar_7 12 a b (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12_c_7 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) (c6 : 6 ≤ b) (cr : b % 8 = 7) (c1 : -2 ≤ b - 2 * a) (c2 : b - 2 * a ≤ 8) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  rw [kVbr_7 u a b (by omega) (by omega) (by omega) (by omega), kVbr_7 12 a b (by omega) (by omega) (by omega) (by omega)]
  all_goals omega
theorem kSV12 (u a b : ℤ) (hu : 12 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 16) : kV u a b ≤ u ↔ kV 12 a b ≤ 12 := by
  by_cases c6 : 6 ≤ b
  swap
  · exact kSV12_s u a b hu h0 h1 hb (by omega)
  by_cases ce : b - 2 * a ≤ -3
  · exact kSV12_b u a b hu h0 h1 hb c6 ce
  have hr : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨ b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
  by_cases c9 : 9 ≤ b - 2 * a
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact kSV12_a_0 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_1 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_2 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_3 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_4 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_5 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_6 u a b hu h0 h1 hb c6 hr c9
    · exact kSV12_a_7 u a b hu h0 h1 hb c6 hr c9
  · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · exact kSV12_c_0 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_1 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_2 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_3 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_4 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_5 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_6 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
    · exact kSV12_c_7 u a b hu h0 h1 hb c6 hr (by omega) (by omega)
theorem kSW12 (u x y : ℤ) (hu : 12 ≤ u) (hb : -16 ≤ x ∧ x ≤ 16 ∧ -16 ≤ y ∧ y ≤ 16) : kW u x y ≤ u ↔ kW 12 x y ≤ 12 := by
  have hx : 0 ≤ kab x ∧ kab x ≤ 16 := by unfold kab; omega
  have hy : 0 ≤ kab y ∧ kab y ≤ 16 := by unfold kab; omega
  unfold kW
  by_cases ho : kab x ≤ kab y
  · rw [if_pos ho, if_pos ho]; exact kSV12 u _ _ hu (by omega) ho (by omega)
  · rw [if_neg ho, if_neg ho]; exact kSV12 u _ _ hu (by omega) (by omega) (by omega)
theorem kSV4 (u a b : ℤ) (hu : 4 ≤ u) (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : b ≤ 5) : kV u a b ≤ u ↔ kV 4 a b ≤ 4 := by
  unfold kV; omega
theorem kSW4 (u x y : ℤ) (hu : 4 ≤ u) (hb : -5 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ 5) : kW u x y ≤ u ↔ kW 4 x y ≤ 4 := by
  have hx : 0 ≤ kab x ∧ kab x ≤ 5 := by unfold kab; omega
  have hy : 0 ≤ kab y ∧ kab y ≤ 5 := by unfold kab; omega
  unfold kW
  by_cases ho : kab x ≤ kab y
  · rw [if_pos ho, if_pos ho]; exact kSV4 u _ _ hu (by omega) ho (by omega)
  · rw [if_neg ho, if_neg ho]; exact kSV4 u _ _ hu (by omega) (by omega) (by omega)
theorem kA1 (x y : ℤ) : kai1 (ka1 x y) (ka2 x y) = x ∧ kai2 (ka1 x y) (ka2 x y) = y := by
  unfold kai1 kai2 ka1 ka2 kab; omega
theorem kAk (x y : ℤ) : (kab x ≤ kab y → kab (ka1 x y) = kab x + 4 ∧ kab (ka2 x y) = kab y + 8) ∧
    (¬ kab x ≤ kab y → kab (ka1 x y) = kab x + 8 ∧ kab (ka2 x y) = kab y + 4) := by
  unfold ka1 ka2 kab; omega
theorem kA2 (s x y : ℤ) (hz : ¬ kZ x y) : kW (s + 4) (ka1 x y) (ka2 x y) = kW s x y + 4 := by
  obtain ⟨h1, h2⟩ := kAk x y
  unfold kZ at hz
  unfold kW
  by_cases ho : kab x ≤ kab y
  · obtain ⟨e1, e2⟩ := h1 ho
    rw [e1, e2, if_pos (show kab x + 4 ≤ kab y + 8 by omega), if_pos ho]
    exact kV4 s _ _ (by omega)
  · obtain ⟨e1, e2⟩ := h2 ho
    rw [e1, e2, if_neg (show ¬ kab x + 8 ≤ kab y + 4 by omega), if_neg ho]
    exact kV4 s _ _ (by omega)
theorem kB1 (x y : ℤ) : kbi1 (kb1 x y) (kb2 x y) = x ∧ kbi2 (kb1 x y) (kb2 x y) = y := by
  unfold kbi1 kbi2 kb1 kb2 kab; omega
theorem kG (x y : ℤ) : kE1 x y ↔ ((kab x ≤ kab y ∧ (4 ≤ x ∨ x ≤ -5) ∧ (8 ≤ y ∨ y ≤ -9) ∧ kab x + 4 ≤ kab y ∧ 14 ≤ kab y) ∨ (¬ kab x ≤ kab y ∧ (8 ≤ x ∨ x ≤ -9) ∧ (4 ≤ y ∨ y ≤ -5) ∧ kab y + 4 < kab x ∧ 14 ≤ kab x)) := by
  unfold kE1 kZ kai1 kai2 ka1 ka2 kab
  omega
theorem kC1 (x y : ℤ) (h1 : ¬ kE1 x y) (h2 : ¬ kZ2 x y) :
    (kab x ≤ kab y ∧ (-4 ≤ x ∧ x ≤ 3) ∧ 17 ≤ kab y) ∨ (¬ kab x ≤ kab y ∧ (-4 ≤ y ∧ y ≤ 3) ∧ 17 ≤ kab x) ∨
    (13 ≤ kab x ∧ 13 ≤ kab y ∧ kab x ≤ kab y + 4 ∧ kab y ≤ kab x + 4 ∧ ¬ (-4 ≤ x ∧ x ≤ 3) ∧ ¬ (-4 ≤ y ∧ y ≤ 3)) := by
  unfold kE1 kZ kai1 kai2 ka1 ka2 at h1
  unfold kZ2 at h2
  unfold kab at h1 h2 ⊢
  omega
theorem kBk (x y : ℤ) : (kab x ≤ kab y → (-4 ≤ x ∧ x ≤ 3) → kab (kb1 x y) = kab x ∧ kab (kb2 x y) = kab y + 8) ∧
    (¬ kab x ≤ kab y → (-4 ≤ y ∧ y ≤ 3) → kab (kb1 x y) = kab x + 8 ∧ kab (kb2 x y) = kab y) ∧
    (¬ (-4 ≤ x ∧ x ≤ 3) → ¬ (-4 ≤ y ∧ y ≤ 3) → kab (kb1 x y) = kab x + 6 ∧ kab (kb2 x y) = kab y + 6) := by
  unfold kb1 kb2 kab; omega
theorem kB2 (s x y : ℤ) (h1 : ¬ kE1 x y) (h2 : ¬ kZ2 x y) : kW (s + 4) (kb1 x y) (kb2 x y) = kW s x y + 4 := by
  obtain ⟨k1, k2, k3⟩ := kBk x y
  have hx : kab x ≤ 4 ∨ 4 < kab x := by omega
  unfold kW
  rcases kC1 x y h1 h2 with ⟨ho, ha, hb⟩ | ⟨ho, ha, hb⟩ | ⟨ha, hb, hc, hd, he, hf⟩
  · obtain ⟨e1, e2⟩ := k1 ho ha
    have hk : kab x ≤ 4 := by unfold kab; omega
    rw [e1, e2, if_pos (show kab x ≤ kab y + 8 by omega), if_pos ho]
    exact kV8 s _ _ (by omega) (by omega)
  · obtain ⟨e1, e2⟩ := k2 ho ha
    have hk : kab y ≤ 4 := by unfold kab; omega
    rw [e1, e2, if_neg (show ¬ kab x + 8 ≤ kab y by omega), if_neg ho]
    exact kV8 s _ _ (by omega) (by omega)
  · obtain ⟨e1, e2⟩ := k3 he hf
    rw [e1, e2]
    by_cases ho : kab x ≤ kab y
    · rw [if_pos (show kab x + 6 ≤ kab y + 6 by omega), if_pos ho]
      exact kV6 s _ _ (by omega) (by omega)
    · rw [if_neg (show ¬ kab x + 6 ≤ kab y + 6 by omega), if_neg ho]
      exact kV6 s _ _ (by omega) (by omega)
theorem kB3 (x y : ℤ) (h1 : ¬ kE1 x y) (h2 : ¬ kZ2 x y) : ¬ kE1 (kb1 x y) (kb2 x y) := by
  rw [kG] at h1 ⊢
  unfold kZ2 at h2
  unfold kb1 kb2 at ⊢
  unfold kab at h1 h2 ⊢
  omega
theorem kF1 (x y : ℤ) (h1 : ¬ kE1 x y) (h2 : ¬ kE2 x y) : -24 ≤ x ∧ x ≤ 24 ∧ -24 ≤ y ∧ y ≤ 24 := by
  unfold kE2 at h2
  rw [kG] at h1 h2
  unfold kZ2 kb1 kb2 kbi1 kbi2 at h2
  unfold kab at h1 h2
  omega
theorem ksplit (M : ℤ) (A B : ℤ → ℤ → Prop) [∀ x y, Decidable (A x y)] [∀ x y, Decidable (B x y)] :
    kS M A = kS M (fun x y => A x y ∧ B x y) + kS M (fun x y => A x y ∧ ¬ B x y) := by
  unfold kS
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hA : A p.1 p.2 <;> by_cases hB : B p.1 p.2 <;> simp [hA, hB]
theorem kbij (M : ℤ) (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)] (f1 f2 g1 g2 : ℤ → ℤ → ℤ)
    (hP : ∀ x y, P x y → Q (f1 x y) (f2 x y) ∧ g1 (f1 x y) (f2 x y) = x ∧ g2 (f1 x y) (f2 x y) = y ∧
      ((-M ≤ f1 x y ∧ f1 x y ≤ M) ∧ (-M ≤ f2 x y ∧ f2 x y ≤ M)))
    (hQ : ∀ x y, Q x y → P (g1 x y) (g2 x y) ∧ f1 (g1 x y) (g2 x y) = x ∧ f2 (g1 x y) (g2 x y) = y ∧
      ((-M ≤ g1 x y ∧ g1 x y ≤ M) ∧ (-M ≤ g2 x y ∧ g2 x y ≤ M))) : kS M P = kS M Q := by
  unfold kS kB
  apply Finset.card_nbij' (fun p : ℤ × ℤ => (f1 p.1 p.2, f2 p.1 p.2)) (fun p : ℤ × ℤ => (g1 p.1 p.2, g2 p.1 p.2))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hP p.1 p.2 hp.2
    exact ⟨h4, h1⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hQ p.1 p.2 hp.2
    exact ⟨h4, h1⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hP p.1 p.2 hp.2
    exact Prod.ext h2 h3
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hQ p.1 p.2 hp.2
    exact Prod.ext h2 h3
theorem kres (M R : ℤ) (hM : R ≤ M) (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)]
    (h : ∀ x y, P x y ↔ (Q x y ∧ (-R ≤ x ∧ x ≤ R ∧ -R ≤ y ∧ y ≤ R))) : kS M P = kS R Q := by
  unfold kS kB
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, h p.1 p.2]
  constructor
  · rintro ⟨_, hq, h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hq⟩
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hq⟩
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hq, h1, h2, h3, h4⟩
theorem kL1 (s M : ℤ) (hM : 2 * (s + 4) ≤ M) :
    kS M (fun x y => kW (s + 4) x y ≤ s + 4 ∧ kE1 x y) = kS M (fun x y => kW s x y ≤ s ∧ ¬ kZ x y) := by
  apply kbij M _ _ kai1 kai2 ka1 ka2
  · intro x y h
    obtain ⟨h1, hz, e1, e2⟩ := h
    have h3 := kA2 s _ _ hz
    rw [e1, e2] at h3
    have hq : kW s (kai1 x y) (kai2 x y) ≤ s := by omega
    have hs := ksupp s _ _ hq
    exact ⟨⟨hq, hz⟩, e1, e2, by omega⟩
  · intro x y h
    obtain ⟨h1, hz⟩ := h
    have h3 := kA2 s x y hz
    obtain ⟨e1, e2⟩ := kA1 x y
    have hp : kW (s + 4) (ka1 x y) (ka2 x y) ≤ s + 4 := by omega
    have hs := ksupp (s + 4) _ _ hp
    refine ⟨⟨hp, ?_⟩, e1, e2, by omega⟩
    unfold kE1
    rw [e1, e2]
    exact ⟨hz, rfl, rfl⟩
theorem kL2 (s M : ℤ) (hM : 2 * (s + 4) ≤ M) :
    kS M (fun x y => (kW s x y ≤ s ∧ ¬ kE1 x y) ∧ ¬ kZ2 x y) = kS M (fun x y => (kW (s + 4) x y ≤ s + 4 ∧ ¬ kE1 x y) ∧ kE2 x y) := by
  apply kbij M _ _ kb1 kb2 kbi1 kbi2
  · intro x y h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := kB2 s x y h2 h3
    obtain ⟨e1, e2⟩ := kB1 x y
    have hp : kW (s + 4) (kb1 x y) (kb2 x y) ≤ s + 4 := by omega
    have hs := ksupp (s + 4) _ _ hp
    refine ⟨⟨⟨hp, kB3 x y h2 h3⟩, ?_⟩, e1, e2, by omega⟩
    unfold kE2
    rw [e1, e2]
    exact ⟨⟨h2, h3⟩, rfl, rfl⟩
  · intro x y h
    obtain ⟨⟨h1, h2⟩, ⟨a1, a2⟩, e1, e2⟩ := h
    have h4 := kB2 s _ _ a1 a2
    rw [e1, e2] at h4
    have hq : kW s (kbi1 x y) (kbi2 x y) ≤ s := by omega
    have hs := ksupp s _ _ hq
    exact ⟨⟨⟨hq, a1⟩, a2⟩, e1, e2, by omega⟩
theorem kN (t : ℕ) (u M : ℤ) (hu : u = (t : ℤ)) (hM : 2 * u ≤ M) : cnt t = kS M (fun x y => kW u x y ≤ u) := by
  subst hu
  rw [kcnt]
  unfold kS kB
  apply Finset.card_nbij' (fun p : ℕ × ℕ => ((p.1 : ℤ) - 2 * (t : ℤ), (p.2 : ℤ) - 2 * (t : ℤ)))
    (fun p : ℤ × ℤ => ((p.1 + 2 * (t : ℤ)).toNat, (p.2 + 2 * (t : ℤ)).toNat))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    have hs := ksupp _ _ _ hp.2
    have e1 : (((p.1 + 2 * (t : ℤ)).toNat : ℕ) : ℤ) - 2 * (t : ℤ) = p.1 := by omega
    have e2 : (((p.2 + 2 * (t : ℤ)).toNat : ℕ) : ℤ) - 2 * (t : ℤ) = p.2 := by omega
    rw [e1, e2]
    exact ⟨by omega, hp.2⟩
  · intro p hp
    exact Prod.ext (by show ((p.1 : ℤ) - 2 * (t : ℤ) + 2 * (t : ℤ)).toNat = p.1; omega)
      (by show ((p.2 : ℤ) - 2 * (t : ℤ) + 2 * (t : ℤ)).toNat = p.2; omega)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hs := ksupp _ _ _ hp.2
    exact Prod.ext (by show (((p.1 + 2 * (t : ℤ)).toNat : ℕ) : ℤ) - 2 * (t : ℤ) = p.1; omega)
      (by show (((p.2 + 2 * (t : ℤ)).toNat : ℕ) : ℤ) - 2 * (t : ℤ) = p.2; omega)
theorem kd1 (w M : ℤ) (hw : 18 ≤ w) (hM : 24 ≤ M) : kS M (fun x y => (kW w x y ≤ w ∧ ¬ kE1 x y) ∧ ¬ kE2 x y) =
    kS 24 (fun x y => (kW 18 x y ≤ 18 ∧ ¬ kE1 x y) ∧ ¬ kE2 x y) := by
  apply kres M 24 hM
  intro x y
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hb := kF1 x y h2 h3
    exact ⟨⟨⟨(kSW18 w x y hw hb).mp h1, h2⟩, h3⟩, hb⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hb⟩
    exact ⟨⟨(kSW18 w x y hw hb).mpr h1, h2⟩, h3⟩
theorem kd2 (w M : ℤ) (hw : 12 ≤ w) (hM : 16 ≤ M) : kS M (fun x y => (kW w x y ≤ w ∧ ¬ kE1 x y) ∧ kZ2 x y) =
    kS 16 (fun x y => (kW 12 x y ≤ 12 ∧ ¬ kE1 x y) ∧ kZ2 x y) := by
  apply kres M 16 hM
  intro x y
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hb : -16 ≤ x ∧ x ≤ 16 ∧ -16 ≤ y ∧ y ≤ 16 := by unfold kZ2 kab at h3; omega
    exact ⟨⟨⟨(kSW12 w x y hw hb).mp h1, h2⟩, h3⟩, hb⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hb⟩
    exact ⟨⟨(kSW12 w x y hw hb).mpr h1, h2⟩, h3⟩
theorem kd3 (w M : ℤ) (hw : 4 ≤ w) (hM : 5 ≤ M) : kS M (fun x y => kW w x y ≤ w ∧ kZ x y) =
    kS 5 (fun x y => kW 4 x y ≤ 4 ∧ kZ x y) := by
  apply kres M 5 hM
  intro x y
  constructor
  · rintro ⟨h1, h3⟩
    have hb : -5 ≤ x ∧ x ≤ 5 ∧ -5 ≤ y ∧ y ≤ 5 := by unfold kZ kab at h3; omega
    exact ⟨⟨(kSW4 w x y hw hb).mp h1, h3⟩, hb⟩
  · rintro ⟨⟨h1, h3⟩, hb⟩
    exact ⟨(kSW4 w x y hw hb).mpr h1, h3⟩
theorem kf1 : kS 24 (fun x y => (kW 18 x y ≤ 18 ∧ ¬ kE1 x y) ∧ ¬ kE2 x y) = 849 := by
  unfold kS kB; decide +kernel
theorem kf2 : kS 16 (fun x y => (kW 12 x y ≤ 12 ∧ ¬ kE1 x y) ∧ kZ2 x y) = 561 := by
  unfold kS kB; decide +kernel
theorem kD4big (t : ℕ) (ht : 6 ≤ t) : cnt (t + 12) + cnt (t + 4) = 2 * cnt (t + 8) + 288 := by
  have hM : (24 : ℤ) ≤ 2 * (t : ℤ) + 24 := by omega
  have n0 := kN (t + 4) ((t : ℤ) + 4) (2 * (t : ℤ) + 24) (by push_cast; ring) (by omega)
  have n1 := kN (t + 8) ((t : ℤ) + 4 + 4) (2 * (t : ℤ) + 24) (by push_cast; ring) (by omega)
  have n2 := kN (t + 12) ((t : ℤ) + 4 + 4 + 4) (2 * (t : ℤ) + 24) (by push_cast; ring) (by omega)
  have a1 := ksplit (2 * (t : ℤ) + 24) (fun x y => kW ((t : ℤ) + 4 + 4 + 4) x y ≤ (t : ℤ) + 4 + 4 + 4) kE1
  have a2 := kL1 ((t : ℤ) + 4 + 4) (2 * (t : ℤ) + 24) (by omega)
  have a3 := ksplit (2 * (t : ℤ) + 24) (fun x y => kW ((t : ℤ) + 4 + 4) x y ≤ (t : ℤ) + 4 + 4) kZ
  have b1 := ksplit (2 * (t : ℤ) + 24) (fun x y => kW ((t : ℤ) + 4 + 4) x y ≤ (t : ℤ) + 4 + 4) kE1
  have b2 := kL1 ((t : ℤ) + 4) (2 * (t : ℤ) + 24) (by omega)
  have b3 := ksplit (2 * (t : ℤ) + 24) (fun x y => kW ((t : ℤ) + 4) x y ≤ (t : ℤ) + 4) kZ
  have c1 := ksplit (2 * (t : ℤ) + 24) (fun x y => kW ((t : ℤ) + 4 + 4 + 4) x y ≤ (t : ℤ) + 4 + 4 + 4 ∧ ¬ kE1 x y) kE2
  have c2 := kL2 ((t : ℤ) + 4 + 4) (2 * (t : ℤ) + 24) (by omega)
  have c3 := ksplit (2 * (t : ℤ) + 24) (fun x y => kW ((t : ℤ) + 4 + 4) x y ≤ (t : ℤ) + 4 + 4 ∧ ¬ kE1 x y) kZ2
  have d1 := kd1 ((t : ℤ) + 4 + 4 + 4) (2 * (t : ℤ) + 24) (by omega) hM
  have d2 := kd2 ((t : ℤ) + 4 + 4) (2 * (t : ℤ) + 24) (by omega) (by omega)
  have d3 := kd3 ((t : ℤ) + 4 + 4) (2 * (t : ℤ) + 24) (by omega) (by omega)
  have d4 := kd3 ((t : ℤ) + 4) (2 * (t : ℤ) + 24) (by omega) (by omega)
  have f1 := kf1
  have f2 := kf2
  beta_reduce at a1 a3 b1 b3 c1 c3
  omega
theorem kD4s0 : cnt (0 + 12) + cnt (0 + 4) = 2 * cnt (0 + 8) + 288 := by
  simp only [Nat.reduceAdd, Nat.reduceMul, kc12, kc4, kc8]
theorem kD4s1 : cnt (1 + 12) + cnt (1 + 4) = 2 * cnt (1 + 8) + 288 := by
  simp only [Nat.reduceAdd, Nat.reduceMul, kc13, kc5, kc9]
theorem kD4s2 : cnt (2 + 12) + cnt (2 + 4) = 2 * cnt (2 + 8) + 288 := by
  simp only [Nat.reduceAdd, Nat.reduceMul, kc14, kc6, kc10]
theorem kD4s3 : cnt (3 + 12) + cnt (3 + 4) = 2 * cnt (3 + 8) + 288 := by
  simp only [Nat.reduceAdd, Nat.reduceMul, kc15, kc7, kc11]
theorem kD4s4 : cnt (4 + 12) + cnt (4 + 4) = 2 * cnt (4 + 8) + 288 := by
  simp only [Nat.reduceAdd, Nat.reduceMul, kc16, kc8, kc12]
theorem kD4s5 : cnt (5 + 12) + cnt (5 + 4) = 2 * cnt (5 + 8) + 288 := by
  simp only [Nat.reduceAdd, Nat.reduceMul, kc17, kc9, kc13]
theorem kD4 (t : ℕ) : cnt (t + 12) + cnt (t + 4) = 2 * cnt (t + 8) + 288 := by
  rcases Nat.lt_or_ge t 6 with h | h
  · interval_cases t
    · exact kD4s0
    · exact kD4s1
    · exact kD4s2
    · exact kD4s3
    · exact kD4s4
    · exact kD4s5
  · exact kD4big t h

theorem kav0 : a 0 = 1 := kc0
theorem kav1 : a 1 = 9 := kc1
theorem kav2 : a 2 = 41 := kc2
theorem kav3 : a 3 = 73 := kc3
theorem kav4 : a 4 = 145 := kc4
theorem kav5 : a 5 = 185 := kc5
theorem kav6 : a 6 = 321 := kc6
theorem kav7 : a 7 = 385 := kc7
theorem kav8 : a 8 = 577 := kc8
theorem kav9 : a 9 = 649 := kc9
theorem kav10 : a 10 = 881 := kc10
theorem kav11 : a 11 = 993 := kc11
theorem kav12 : a 12 = 1297 := kc12

theorem p11_rec : ∀ m : ℕ, (a (m + 13) : ℤ) = a (m + 12) + 2 * a (m + 9) - 2 * a (m + 8) - a (m + 5) + a (m + 4) := by
    intro m
    have h1 : cnt (m + 13) + cnt (m + 5) = 2 * cnt (m + 9) + 288 := kD4 (m + 1)
    have h2 : cnt (m + 12) + cnt (m + 4) = 2 * cnt (m + 8) + 288 := kD4 m
    unfold a
    omega

theorem p11_s0 (n : ℕ) (h0 : 0 ≤ n) (h : n < 5) :
    coeff n (C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 0) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 1) + C (-2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 4) + C (2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 5) + C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 8) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 9)) =
    coeff n (C (1 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 0) + C (8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 1) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 2) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 3) + C (70 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 4) + C (24 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 5) + C (72 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 6) + C (49 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 8) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 10) + C (16 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 11) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 12)) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
  interval_cases n <;> norm_num [kav0, kav1, kav2, kav3, kav4, kav5, kav6, kav7, kav8, kav9, kav10, kav11, kav12]

theorem p11_s1 (n : ℕ) (h0 : 5 ≤ n) (h : n < 9) :
    coeff n (C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 0) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 1) + C (-2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 4) + C (2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 5) + C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 8) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 9)) =
    coeff n (C (1 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 0) + C (8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 1) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 2) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 3) + C (70 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 4) + C (24 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 5) + C (72 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 6) + C (49 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 8) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 10) + C (16 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 11) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 12)) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
  interval_cases n <;> norm_num [kav0, kav1, kav2, kav3, kav4, kav5, kav6, kav7, kav8, kav9, kav10, kav11, kav12]

theorem p11_s2 (n : ℕ) (h0 : 9 ≤ n) (h : n < 13) :
    coeff n (C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 0) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 1) + C (-2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 4) + C (2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 5) + C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 8) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 9)) =
    coeff n (C (1 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 0) + C (8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 1) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 2) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 3) + C (70 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 4) + C (24 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 5) + C (72 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 6) + C (49 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 8) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 10) + C (16 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 11) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 12)) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
  interval_cases n <;> norm_num [kav0, kav1, kav2, kav3, kav4, kav5, kav6, kav7, kav8, kav9, kav10, kav11, kav12]

theorem p11_coefL (f : ℕ → ℤ) (m : ℕ) :
    coeff (m + 13) (C (1 : ℤ) * ((mk f) * X ^ 0) + C (-1 : ℤ) * ((mk f) * X ^ 1) + C (-2 : ℤ) * ((mk f) * X ^ 4) + C (2 : ℤ) * ((mk f) * X ^ 5) + C (1 : ℤ) * ((mk f) * X ^ 8) + C (-1 : ℤ) * ((mk f) * X ^ 9)) =
    (1 : ℤ) * f (m + 13) + (-1 : ℤ) * f (m + 12) + (-2 : ℤ) * f (m + 9) + (2 : ℤ) * f (m + 8) + (1 : ℤ) * f (m + 5) + (-1 : ℤ) * f (m + 4) := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have e1 : m + 13 - 1 = m + 12 := by omega
  have e4 : m + 13 - 4 = m + 9 := by omega
  have e5 : m + 13 - 5 = m + 8 := by omega
  have e8 : m + 13 - 8 = m + 5 := by omega
  have e9 : m + 13 - 9 = m + 4 := by omega
  have c0 : 0 ≤ m + 13 := by omega
  have c1 : 1 ≤ m + 13 := by omega
  have c4 : 4 ≤ m + 13 := by omega
  have c5 : 5 ≤ m + 13 := by omega
  have c8 : 8 ≤ m + 13 := by omega
  have c9 : 9 ≤ m + 13 := by omega
  simp only [Nat.sub_zero, e1, e4, e5, e8, e9, if_pos c0, if_pos c1, if_pos c4, if_pos c5, if_pos c8, if_pos c9]
theorem p11_coefR (m : ℕ) :
    coeff (m + 13) (C (1 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 0) + C (8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 1) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 2) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 3) + C (70 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 4) + C (24 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 5) + C (72 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 6) + C (49 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 8) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 10) + C (16 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 11) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 12)) = 0 := by
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one]
  have e1 : m + 13 - 1 = m + 12 := by omega
  have e2 : m + 13 - 2 = m + 11 := by omega
  have e3 : m + 13 - 3 = m + 10 := by omega
  have e4 : m + 13 - 4 = m + 9 := by omega
  have e5 : m + 13 - 5 = m + 8 := by omega
  have e6 : m + 13 - 6 = m + 7 := by omega
  have e8 : m + 13 - 8 = m + 5 := by omega
  have e10 : m + 13 - 10 = m + 3 := by omega
  have e11 : m + 13 - 11 = m + 2 := by omega
  have e12 : m + 13 - 12 = m + 1 := by omega
  have c0 : 0 ≤ m + 13 := by omega
  have c1 : 1 ≤ m + 13 := by omega
  have c2 : 2 ≤ m + 13 := by omega
  have c3 : 3 ≤ m + 13 := by omega
  have c4 : 4 ≤ m + 13 := by omega
  have c5 : 5 ≤ m + 13 := by omega
  have c6 : 6 ≤ m + 13 := by omega
  have c8 : 8 ≤ m + 13 := by omega
  have c10 : 10 ≤ m + 13 := by omega
  have c11 : 11 ≤ m + 13 := by omega
  have c12 : 12 ≤ m + 13 := by omega
  have z0 : ¬ (m + 13 = 0) := by omega
  have z1 : ¬ (m + 12 = 0) := by omega
  have z2 : ¬ (m + 11 = 0) := by omega
  have z3 : ¬ (m + 10 = 0) := by omega
  have z4 : ¬ (m + 9 = 0) := by omega
  have z5 : ¬ (m + 8 = 0) := by omega
  have z6 : ¬ (m + 7 = 0) := by omega
  have z8 : ¬ (m + 5 = 0) := by omega
  have z10 : ¬ (m + 3 = 0) := by omega
  have z11 : ¬ (m + 2 = 0) := by omega
  have z12 : ¬ (m + 1 = 0) := by omega
  simp only [Nat.sub_zero, e1, e2, e3, e4, e5, e6, e8, e10, e11, e12, if_pos c0, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_pos c5, if_pos c6, if_pos c8, if_pos c10, if_pos c11, if_pos c12, if_neg z0, if_neg z1, if_neg z2, if_neg z3, if_neg z4, if_neg z5, if_neg z6, if_neg z8, if_neg z10, if_neg z11, if_neg z12]
  all_goals norm_num
theorem p11_large (m : ℕ) :
    coeff (m + 13) (C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 0) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 1) + C (-2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 4) + C (2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 5) + C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 8) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 9)) =
    coeff (m + 13) (C (1 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 0) + C (8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 1) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 2) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 3) + C (70 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 4) + C (24 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 5) + C (72 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 6) + C (49 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 8) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 10) + C (16 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 11) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 12)) := by
  have h1 : coeff (m + 13) (C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 0) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 1) + C (-2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 4) + C (2 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 5) + C (1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 8) + C (-1 : ℤ) * ((mk (fun n => (a n : ℤ))) * X ^ 9)) =
    (1 : ℤ) * (a (m + 13) : ℤ) + (-1 : ℤ) * (a (m + 12) : ℤ) + (-2 : ℤ) * (a (m + 9) : ℤ) + (2 : ℤ) * (a (m + 8) : ℤ) + (1 : ℤ) * (a (m + 5) : ℤ) + (-1 : ℤ) * (a (m + 4) : ℤ) := p11_coefL (fun n => (a n : ℤ)) m
  have h2 := p11_coefR m
  have hr := p11_rec m
  rw [h1, h2]
  linarith


theorem p11_gf : mk (fun n => (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
      (1 + 8 * X + 32 * X ^ 2 + 32 * X ^ 3 + 70 * X ^ 4 + 24 * X ^ 5 + 72 * X ^ 6 + 49 * X ^ 8 - 8 * X ^ 10 + 16 * X ^ 11 - 8 * X ^ 12 : PowerSeries ℤ) := by
  have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
      C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-2 : ℤ) * (S * X ^ 4) + C (2 : ℤ) * (S * X ^ 5) + C (1 : ℤ) * (S * X ^ 8) + C (-1 : ℤ) * (S * X ^ 9) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 + 8 * X + 32 * X ^ 2 + 32 * X ^ 3 + 70 * X ^ 4 + 24 * X ^ 5 + 72 * X ^ 6 + 49 * X ^ 8 - 8 * X ^ 10 + 16 * X ^ 11 - 8 * X ^ 12 : PowerSeries ℤ) =
      C (1 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 0) + C (8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 1) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 2) + C (32 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 3) + C (70 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 4) + C (24 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 5) + C (72 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 6) + C (49 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 8) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 10) + C (16 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 11) + C (-8 : ℤ) * ((1 : PowerSeries ℤ) * X ^ 12) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  rcases Nat.lt_or_ge n 13 with h | h
  · rcases Nat.lt_or_ge n 5 with h1 | h1
    · exact p11_s0 n (Nat.zero_le n) h1
    rcases Nat.lt_or_ge n 9 with h2 | h2
    · exact p11_s1 n h1 h2
    · exact p11_s2 n h2 h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    exact p11_large m

end A322055Corrected

open OMA.S_oeis_a322055 A322055Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a322055.main := by
  refine ⟨?_, p11_gf⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  have e1 : m + 13 - 1 = m + 12 := by omega
  have e2 : m + 13 - 2 = m + 11 := by omega
  have e3 : m + 13 - 3 = m + 10 := by omega
  have e4 : m + 13 - 4 = m + 9 := by omega
  have e5 : m + 13 - 5 = m + 8 := by omega
  have e6 : m + 13 - 6 = m + 7 := by omega
  have e8 : m + 13 - 8 = m + 5 := by omega
  have e9 : m + 13 - 9 = m + 4 := by omega
  have e10 : m + 13 - 10 = m + 3 := by omega
  have e11 : m + 13 - 11 = m + 2 := by omega
  have e12 : m + 13 - 12 = m + 1 := by omega
  rw [e1, e4, e5, e8, e9]
  exact p11_rec m

