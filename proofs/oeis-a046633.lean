import OMAStatements.S_oeis_a046633

import Mathlib

/-!
# OEIS A046633: the recurrence and generating function for the number of cubic residues modulo 5^n

a(n + 3) = a(n) + 4 * 5^(n + 2): cubing permutes the residues prime to 5, the other cubes are 125 * (a cube mod 5^n).
-/

namespace OeisA046633Corrected
open OMA.S_oeis_a046633

/-- The set of cubes modulo `5 ^ N`, as residues in `[0, 5 ^ N)`. -/
def p136C (N : ℕ) : Finset ℕ := (Finset.range (5 ^ N)).image (fun x => x ^ 3 % 5 ^ N)

/-- The residues in `[0, 5 ^ N)` not divisible by 5. -/
def p136R (N : ℕ) : Finset ℕ := (Finset.range (5 ^ N)).filter (fun r => ¬ 5 ∣ r)

theorem p136_a_eq (n : ℕ) : a n = (p136C n).card := rfl

theorem p136_c5 (r s : ℕ) (hr : r < 5) (hs : s < 5) (h : r ^ 3 % 5 = s ^ 3 % 5) : r = s := by
  interval_cases r <;> interval_cases s <;> simp_all

theorem p136_q5 (r : ℕ) (hr : r < 5) (h0 : r ≠ 0) : (r ^ 2 + r * r + r ^ 2) % 5 ≠ 0 := by
  interval_cases r <;> simp_all

theorem p136_cube_diff (x y : ℕ) (h : y ≤ x) : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have e : (y + d) ^ 3 = y ^ 3 + d * ((y + d) ^ 2 + (y + d) * y + y ^ 2) := by ring
  rw [e, Nat.add_sub_cancel_left]

/-- 5 divides a cube residue modulo `5 ^ N` (N ≥ 1) only if it divides the base. -/
theorem p136_dvd_base (N x : ℕ) (hN : 1 ≤ N) (h : 5 ∣ x ^ 3 % 5 ^ N) : 5 ∣ x := by
  have h3 : 5 ∣ x ^ 3 := by
    rw [← Nat.div_add_mod (x ^ 3) (5 ^ N)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _) h
  exact Nat.Prime.dvd_of_dvd_pow Nat.prime_five h3

/-- Cubing is injective modulo `5 ^ N` on residues prime to 5. -/
theorem p136_inj_le (N x y : ℕ) (hN : 1 ≤ N) (hx : ¬ 5 ∣ x) (hle : y ≤ x)
    (h : x ^ 3 % 5 ^ N = y ^ 3 % 5 ^ N) : 5 ^ N ∣ x - y := by
  have h5 : x ^ 3 ≡ y ^ 3 [MOD 5] := Nat.ModEq.of_dvd (dvd_pow_self 5 (by omega)) h
  have hx5 : x ≡ x % 5 [MOD 5] := (Nat.mod_modEq x 5).symm
  have hy5 : y ≡ y % 5 [MOD 5] := (Nat.mod_modEq y 5).symm
  have hc : (x % 5) ^ 3 % 5 = (y % 5) ^ 3 % 5 :=
    ((hx5.pow 3).symm.trans (h5.trans (hy5.pow 3)))
  have hxy : x % 5 = y % 5 :=
    p136_c5 _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hc
  have hq : x ^ 2 + x * y + y ^ 2 ≡ (x % 5) ^ 2 + (x % 5) * (x % 5) + (x % 5) ^ 2 [MOD 5] := by
    have hy5' : y ≡ x % 5 [MOD 5] := by rw [hxy]; exact hy5
    exact ((hx5.pow 2).add (hx5.mul hy5')).add (hy5'.pow 2)
  have hnd : ¬ 5 ∣ x ^ 2 + x * y + y ^ 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    intro h0
    have hq' : (x ^ 2 + x * y + y ^ 2) % 5 = ((x % 5) ^ 2 + (x % 5) * (x % 5) + (x % 5) ^ 2) % 5 := hq
    rw [h0] at hq'
    exact p136_q5 (x % 5) (Nat.mod_lt _ (by norm_num))
      (fun e => hx (Nat.dvd_of_mod_eq_zero e)) hq'.symm
  have hcop : Nat.Coprime (5 ^ N) (x ^ 2 + x * y + y ^ 2) :=
    Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd)
  have hd : 5 ^ N ∣ x ^ 3 - y ^ 3 :=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle 3)).mp h.symm
  rw [p136_cube_diff x y hle] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_right hcop hd

theorem p136_inj (N x y : ℕ) (hN : 1 ≤ N) (hx : ¬ 5 ∣ x) (hy : ¬ 5 ∣ y) (hxM : x < 5 ^ N)
    (hyM : y < 5 ^ N) (h : x ^ 3 % 5 ^ N = y ^ 3 % 5 ^ N) : x = y := by
  rcases le_total y x with hle | hle
  · have hd := p136_inj_le N x y hN hx hle h
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd := p136_inj_le N y x hN hy hle h.symm
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- Every residue prime to 5 is a cube modulo `5 ^ N`. -/
theorem p136_units_sub (N : ℕ) (hN : 1 ≤ N) : p136R N ⊆ p136C N := by
  have hmaps : ((p136R N).image (fun x => x ^ 3 % 5 ^ N)) ⊆ p136R N := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    rw [p136R, Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨Nat.mod_lt _ (by positivity), fun h5 => hx.2 (p136_dvd_base N x hN h5)⟩
  have hcard : (p136R N).card ≤ ((p136R N).image (fun x => x ^ 3 % 5 ^ N)).card := by
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    rw [Finset.mem_coe, p136R, Finset.mem_filter, Finset.mem_range] at hx hy
    exact p136_inj N x y hN hx.2 hy.2 hx.1 hy.1 hxy
  have heq := Finset.eq_of_subset_of_card_le hmaps hcard
  intro r hr
  rw [← heq] at hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  rw [p136R, Finset.mem_filter] at hx
  exact Finset.mem_image.mpr ⟨x, hx.1, rfl⟩

theorem p136_units_eq (N : ℕ) (hN : 1 ≤ N) : (p136C N).filter (fun r => ¬ 5 ∣ r) = p136R N := by
  apply Finset.Subset.antisymm
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr.1
    rw [p136R, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by positivity), hr.2⟩
  · intro r hr
    rw [Finset.mem_filter]
    refine ⟨p136_units_sub N hN hr, ?_⟩
    rw [p136R, Finset.mem_filter] at hr
    exact hr.2

theorem p136_card_R (n : ℕ) : (p136R (n + 3)).card = 4 * 5 ^ (n + 2) := by
  have hmult : (Finset.range (5 ^ (n + 3))).filter (fun r => 5 ∣ r) =
      (Finset.range (5 ^ (n + 2))).image (fun y => 5 * y) := by
    ext r
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    have hp : 5 ^ (n + 3) = 5 * 5 ^ (n + 2) := by ring
    rw [hp]
    constructor
    · rintro ⟨h1, ⟨y, rfl⟩⟩
      exact ⟨y, Finset.mem_range.mpr (by omega), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.mem_range] at hy
      exact ⟨by omega, dvd_mul_right 5 y⟩
  have hc1 : ((Finset.range (5 ^ (n + 3))).filter (fun r => 5 ∣ r)).card = 5 ^ (n + 2) := by
    rw [hmult, Finset.card_image_of_injective _ (fun u v (h : 5 * u = 5 * v) => by omega),
      Finset.card_range]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.range (5 ^ (n + 3))) (fun r => 5 ∣ r)
  rw [hc1, Finset.card_range] at hsum
  have hp : 5 ^ (n + 3) = 5 * 5 ^ (n + 2) := by ring
  show ((Finset.range (5 ^ (n + 3))).filter (fun r => ¬ 5 ∣ r)).card = 4 * 5 ^ (n + 2)
  omega

theorem p136_nonunits_eq (n : ℕ) :
    (p136C (n + 3)).filter (fun r => 5 ∣ r) = (p136C n).image (fun r => 125 * r) := by
  have hp : 5 ^ (n + 3) = 125 * 5 ^ n := by ring
  ext r
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hr, h5⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y, rfl⟩ := p136_dvd_base (n + 3) x (by omega) h5
    refine ⟨(y % 5 ^ n) ^ 3 % 5 ^ n, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨y % 5 ^ n, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), rfl⟩
    · rw [← Nat.pow_mod, hp, ← Nat.mul_mod_mul_left]
      congr 1
      ring
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_range] at hz
    refine ⟨Finset.mem_image.mpr ⟨5 * z, Finset.mem_range.mpr (by rw [hp]; omega), ?_⟩,
      dvd_mul_of_dvd_left (by norm_num) _⟩
    rw [hp, ← Nat.mul_mod_mul_left]
    congr 1
    ring

theorem p136_rec (n : ℕ) : a (n + 3) = a n + 4 * 5 ^ (n + 2) := by
  rw [p136_a_eq, p136_a_eq, ← Finset.card_filter_add_card_filter_not (fun r => 5 ∣ r),
    p136_nonunits_eq, p136_units_eq (n + 3) (by omega), p136_card_R,
    Finset.card_image_of_injective _ (fun u v (h : 125 * u = 125 * v) => by omega)]

theorem p136_a0 : a 0 = 1 := by decide

theorem p136_a1 : a 1 = 5 := by decide

theorem p136_a2 : a 2 = 21 := by decide

theorem p136_a3 : a 3 = 101 := by
  have h := p136_rec 0
  norm_num [p136_a0] at h
  exact h

end OeisA046633Corrected

open OMA.S_oeis_a046633 OeisA046633Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a046633.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 3 = m + 1 := by omega
    have e3 : m + 4 - 4 = m := by omega
    rw [e1, e2, e3]
    have r1 : a (m + 4) = a (m + 1) + 4 * 5 ^ (m + 3) := p136_rec (m + 1)
    have r0 : a (m + 3) = a m + 4 * 5 ^ (m + 2) := p136_rec m
    rw [r1, r0]
    push_cast
    ring
  · show (PowerSeries.X - 1) * (PowerSeries.C 5 * PowerSeries.X - 1) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.mk (fun n => (a n : ℚ)) =
      1 - PowerSeries.C 4 * PowerSeries.X ^ 2 - PowerSeries.C 5 * PowerSeries.X ^ 3
    have hD : ((PowerSeries.X - 1) * (PowerSeries.C 5 * PowerSeries.X - 1) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries ℚ) =
        1 - PowerSeries.C 5 * PowerSeries.X ^ 1 - PowerSeries.X ^ 3 +
          PowerSeries.C 5 * PowerSeries.X ^ 4 := by
      ring
    rw [hD, add_mul, sub_mul, sub_mul, one_mul, mul_assoc (PowerSeries.C 5),
      mul_assoc (PowerSeries.C 5)]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n <;> simp [p136_a0, p136_a1, p136_a2, p136_a3] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have e1 : m + 4 - 1 = m + 3 := by omega
      have e2 : m + 4 - 3 = m + 1 := by omega
      have e3 : m + 4 - 4 = m := by omega
      simp only [e1, e2, e3]
      have r1 : a (m + 4) = a (m + 1) + 4 * 5 ^ (m + 3) := p136_rec (m + 1)
      have r0 : a (m + 3) = a m + 4 * 5 ^ (m + 2) := p136_rec m
      have q1 : (a (m + 4) : ℚ) = (a (m + 1) : ℚ) + 4 * 5 ^ (m + 3) := by
        rw [r1]; push_cast; ring
      have q0 : (a (m + 3) : ℚ) = (a m : ℚ) + 4 * 5 ^ (m + 2) := by
        rw [r0]; push_cast; ring
      simp
      rw [q1, q0]
      ring
