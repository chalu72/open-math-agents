import OMAStatements.S_mo_326099

import Mathlib

/-!
# The bound q^(2+ε) + D² fails for the gcd(h + h', q) sum over h, h' = 1, ..., q - 1

For q prime and 1 ≤ D < q, with ζ = e(1/q): gcd(h + h', q) is q when h' = q - h and 1 otherwise (`p395_gcd`); a
sum of η^h over h = 1, ..., q - 1 is -1 for a q-th root of unity η ≠ 1 (`p395_geom`). So for fixed d, d' the inner
sum is 1 + (q - 1) V with V = q - 1 if d = d' and V = -1 otherwise (`p395_inner`, `p395_V`), and the whole sum is
D (D + (q - 1)(q - D)) (`p395_closed`), a non-negative real number. With ε = 1/2, D = q / 2 and a prime q large
against C this is at least (9/64) q³, while C (q^(5/2) + D²) ≤ 2 C q² √q (`p395_real`, `p395_contra`).
-/

namespace Mo326099Corrected
open OMA.S_mo_326099

theorem p395_geom (η : ℂ) (m : ℕ) (h1 : η ^ (m + 1) = 1) (hne : η ≠ 1) :
    ∑ h ∈ Finset.range m, η ^ (h + 1) = -1 := by
  have h2 : (η - 1) * ∑ i ∈ Finset.range (m + 1), η ^ i = 0 := by
    rw [mul_geom_sum, h1, sub_self]
  have h3 : ∑ i ∈ Finset.range (m + 1), η ^ i = 0 :=
    (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  rw [Finset.sum_range_succ', pow_zero] at h3
  linear_combination h3

theorem p395_gcd (m h h' : ℕ) (hp : Nat.Prime (m + 2)) (hh : h ≤ m) (hh' : h' ≤ m) :
    ((Nat.gcd ((h + 1) + (h' + 1)) (m + 2) : ℕ) : ℂ) =
      1 + if h' = m - h then ((m : ℂ) + 1) else 0 := by
  by_cases hc : h' = m - h
  · rw [if_pos hc]
    have e : (h + 1) + (h' + 1) = m + 2 := by omega
    rw [e, Nat.gcd_self]
    push_cast
    ring
  · rw [if_neg hc]
    have hnd : ¬ (m + 2) ∣ ((h + 1) + (h' + 1)) := by
      intro hd
      have e := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      omega
    have e : Nat.gcd ((h + 1) + (h' + 1)) (m + 2) = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
    rw [e, Nat.cast_one, add_zero]

theorem p395_prim (q : ℕ) (hq : q ≠ 0) : IsPrimitiveRoot (phase q) q := by
  unfold phase
  exact Complex.isPrimitiveRoot_exp q hq

theorem p395_V (m d d' : ℕ) (hd : d + 1 < m + 2) (hd' : d' + 1 < m + 2) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (m + 2)) :
    ∑ h ∈ Finset.range (m + 1), ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (m - h + 1)) =
      if d = d' then ((m : ℂ) + 1) else -1 := by
  have hq1 : ζ ^ (m + 2) = 1 := hζ.pow_eq_one
  have hk : ∀ k : ℕ, (ζ ^ k) ^ (m + 1 + 1) = 1 := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul]
    exact (congrArg (fun z : ℂ => z ^ k) hq1).trans (one_pow k)
  have hne0 : ∀ k : ℕ, ζ ^ k ≠ 0 := fun k => pow_ne_zero k (hζ.ne_zero (by omega))
  have hterm : ∀ h ∈ Finset.range (m + 1),
      ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (m - h + 1)) =
        (ζ ^ (d + 1) * (ζ ^ (d' + 1))⁻¹) ^ (h + 1) := by
    intro h hh
    have hh2 : h < m + 1 := Finset.mem_range.1 hh
    obtain ⟨j, hj⟩ : ∃ j, m = h + j := ⟨m - h, by omega⟩
    have hmj : m - h = j := by omega
    have e : ζ ^ ((d' + 1) * (m - h + 1)) * ζ ^ ((d' + 1) * (h + 1)) = 1 := by
      rw [hmj, ← pow_add,
        show (d' + 1) * (j + 1) + (d' + 1) * (h + 1) = (m + 2) * (d' + 1) by rw [hj]; ring,
        pow_mul, hq1, one_pow]
    rw [pow_add, eq_inv_of_mul_eq_one_left e, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdd : d = d'
  · rw [if_pos hdd, hdd, mul_inv_cancel₀ (hne0 _)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · rw [if_neg hdd]
    apply p395_geom
    · rw [mul_pow, inv_pow, hk, hk, inv_one, mul_one]
    · intro he
      have e2 : ζ ^ (d + 1) = ζ ^ (d' + 1) := (mul_inv_eq_one₀ (hne0 _)).1 he
      have e3 := hζ.pow_inj hd hd' e2
      omega

theorem p395_inner (m d d' : ℕ) (hp : Nat.Prime (m + 2)) (hd : d + 1 < m + 2)
    (hd' : d' + 1 < m + 2) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (m + 2)) :
    ∑ h ∈ Finset.range (m + 1), ∑ h' ∈ Finset.range (m + 1),
      ((Nat.gcd ((h + 1) + (h' + 1)) (m + 2) : ℕ) : ℂ) *
        ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1)) =
      1 + ((m : ℂ) + 1) * (if d = d' then ((m : ℂ) + 1) else -1) := by
  have hq1 : ζ ^ (m + 2) = 1 := hζ.pow_eq_one
  have hU : ∀ k : ℕ, k + 1 < m + 2 →
      ∑ h ∈ Finset.range (m + 1), ζ ^ ((k + 1) * (h + 1)) = -1 := by
    intro k hk
    have e := p395_geom (ζ ^ (k + 1)) (m + 1)
      (by
        rw [← pow_mul, mul_comm, pow_mul]
        exact (congrArg (fun z : ℂ => z ^ (k + 1)) hq1).trans (one_pow (k + 1)))
      (hζ.pow_ne_one_of_pos_of_lt (by omega) hk)
    simp only [pow_mul]
    exact e
  have hin : ∀ h ∈ Finset.range (m + 1), ∑ h' ∈ Finset.range (m + 1),
      ((Nat.gcd ((h + 1) + (h' + 1)) (m + 2) : ℕ) : ℂ) *
        ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1)) =
      -ζ ^ ((d + 1) * (h + 1)) +
        ((m : ℂ) + 1) * ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (m - h + 1)) := by
    intro h hh
    have hh2 : h < m + 1 := Finset.mem_range.1 hh
    have e1 : ∀ h' ∈ Finset.range (m + 1),
        ((Nat.gcd ((h + 1) + (h' + 1)) (m + 2) : ℕ) : ℂ) *
          ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1)) =
        ζ ^ ((d + 1) * (h + 1)) * ζ ^ ((d' + 1) * (h' + 1)) +
          (if h' = m - h then
            ((m : ℂ) + 1) * ζ ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1)) else 0) := by
      intro h' hh'
      have hh3 : h' < m + 1 := Finset.mem_range.1 hh'
      rw [p395_gcd m h h' hp (by omega) (by omega), pow_add]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, hU d' hd',
      Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
    ring
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_neg_distrib, hU d hd,
    ← Finset.mul_sum, p395_V m d d' hd hd' ζ hζ]
  ring

theorem p395_closed (m D : ℕ) (hp : Nat.Prime (m + 2)) (hD : D < m + 2) :
    weightedSum D (m + 2) =
      (D : ℂ) * ((D : ℂ) + ((m : ℂ) + 2 - 1) * ((m : ℂ) + 2 - (D : ℂ))) := by
  unfold weightedSum
  rw [show m + 2 - 1 = m + 1 from rfl]
  have hζ := p395_prim (m + 2) (by omega)
  have e : ∀ d ∈ Finset.range D, ∀ d' ∈ Finset.range D,
      ∑ h ∈ Finset.range (m + 1), ∑ h' ∈ Finset.range (m + 1),
        ((Nat.gcd ((h + 1) + (h' + 1)) (m + 2) : ℕ) : ℂ) *
          phase (m + 2) ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1)) =
        1 + ((m : ℂ) + 1) * (if d = d' then ((m : ℂ) + 1) else -1) := by
    intro d hd d' hd'
    have h1 : d < D := Finset.mem_range.1 hd
    have h2 : d' < D := Finset.mem_range.1 hd'
    exact p395_inner m d d' hp (by omega) (by omega) (phase (m + 2)) hζ
  have e2 : ∀ d ∈ Finset.range D, ∑ d' ∈ Finset.range D,
      ∑ h ∈ Finset.range (m + 1), ∑ h' ∈ Finset.range (m + 1),
        ((Nat.gcd ((h + 1) + (h' + 1)) (m + 2) : ℕ) : ℂ) *
          phase (m + 2) ^ ((d + 1) * (h + 1) + (d' + 1) * (h' + 1)) =
      (D : ℂ) + ((m : ℂ) + 2 - 1) * ((m : ℂ) + 2 - (D : ℂ)) := by
    intro d hd
    have e3 : ∀ d' ∈ Finset.range D,
        (1 + ((m : ℂ) + 1) * (if d = d' then ((m : ℂ) + 1) else -1)) =
          (1 - ((m : ℂ) + 1)) + (if d = d' then ((m : ℂ) + 1) * ((m : ℂ) + 2) else 0) := by
      intro d' _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (e d hd), Finset.sum_congr rfl e3, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, Finset.sum_ite_eq, if_pos hd, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem p395_norm (m D : ℕ) (hp : Nat.Prime (m + 2)) (hD : D < m + 2) :
    ‖weightedSum D (m + 2)‖ =
      (D : ℝ) * ((D : ℝ) + ((m : ℝ) + 2 - 1) * ((m : ℝ) + 2 - (D : ℝ))) := by
  have hD' : (D : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hD.le
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have e : (D : ℂ) * ((D : ℂ) + ((m : ℂ) + 2 - 1) * ((m : ℂ) + 2 - (D : ℂ))) =
      (((D : ℝ) * ((D : ℝ) + ((m : ℝ) + 2 - 1) * ((m : ℝ) + 2 - (D : ℝ))) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [p395_closed m D hp hD, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg hD0 (add_nonneg hD0 (mul_nonneg (by linarith) (by linarith)))

theorem p395_real (C s y : ℝ) (hC : 0 < C) (hx : 4 ≤ s * s) (hs0 : 0 < s)
    (hsC : 32 * C + 2 ≤ s) (hy1 : 2 * y ≤ s * s) (hy2 : s * s ≤ 2 * y + 1)
    (hb : y * (y + (s * s - 1) * (s * s - y)) ≤ C * ((s * s) ^ 2 * s + y ^ 2)) : False := by
  have h1 : 3 * (s * s) / 4 ≤ s * s - 1 := by linarith
  have h2 : 3 * (s * s) / 8 ≤ y := by linarith
  have h3 : (s * s) / 2 ≤ s * s - y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hA : (3 * (s * s) / 4) * ((s * s) / 2) ≤ (s * s - 1) * (s * s - y) :=
    mul_le_mul h1 h3 (by linarith) (by linarith)
  have hA2 : (3 * (s * s) / 8) * ((3 * (s * s) / 4) * ((s * s) / 2)) ≤
      y * (y + (s * s - 1) * (s * s - y)) :=
    mul_le_mul h2 (by linarith) (by positivity) hy0
  have hB0 : y ^ 2 ≤ (s * s) ^ 2 := pow_le_pow_left₀ hy0 (by linarith) 2
  have hB1 : (s * s) ^ 2 ≤ (s * s) ^ 2 * s := le_mul_of_one_le_right (by positivity) hs1
  have hB2 : C * ((s * s) ^ 2 * s + y ^ 2) ≤ C * (2 * ((s * s) ^ 2 * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hpos : 0 < ((s * s) ^ 2 * s) * (9 / 64 * s - 2 * C) :=
    mul_pos (by positivity) (by linarith)
  have e : (3 * (s * s) / 8) * ((3 * (s * s) / 4) * ((s * s) / 2)) - C * (2 * ((s * s) ^ 2 * s)) =
      ((s * s) ^ 2 * s) * (9 / 64 * s - 2 * C) := by ring
  linarith

theorem p395_contra (C : ℝ) (hC : 0 < C) (q D : ℕ) (hp : Nat.Prime q)
    (hN : ⌈(32 * C + 2) ^ 2⌉₊ + 4 ≤ q) (hD1 : 2 * D ≤ q) (hD2 : q ≤ 2 * D + 1)
    (hb : ‖weightedSum D q‖ ≤ C * ((q : ℝ) ^ (2 + (1 / 2 : ℝ)) + (D : ℝ) ^ 2)) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    push_cast
    ring
  have hx4 : (4 : ℝ) ≤ (m : ℝ) + 2 := by
    rw [← hcast]
    exact_mod_cast (by omega : 4 ≤ m + 2)
  have hx0 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have hxN : (32 * C + 2) ^ 2 ≤ (m : ℝ) + 2 := by
    have h1 : (32 * C + 2) ^ 2 ≤ ((⌈(32 * C + 2) ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(32 * C + 2) ^ 2⌉₊ : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈(32 * C + 2) ^ 2⌉₊ ≤ m + 2)
    rw [← hcast]
    linarith
  have hs : Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) = (m : ℝ) + 2 :=
    Real.mul_self_sqrt hx0.le
  have hs0 : 0 < Real.sqrt ((m : ℝ) + 2) := Real.sqrt_pos.2 hx0
  have hsC : 32 * C + 2 ≤ Real.sqrt ((m : ℝ) + 2) :=
    (Real.le_sqrt' (by linarith)).2 hxN
  have hr : ((m : ℝ) + 2) ^ (2 + (1 / 2 : ℝ)) =
      ((m : ℝ) + 2) ^ 2 * Real.sqrt ((m : ℝ) + 2) := by
    rw [Real.rpow_add hx0, Real.rpow_two, Real.sqrt_eq_rpow]
  have hy1 : 2 * (D : ℝ) ≤ (m : ℝ) + 2 := by
    rw [← hcast]
    exact_mod_cast hD1
  have hy2 : (m : ℝ) + 2 ≤ 2 * (D : ℝ) + 1 := by
    rw [← hcast]
    exact_mod_cast hD2
  rw [p395_norm m D hp (by omega), hcast, hr] at hb
  apply p395_real C (Real.sqrt ((m : ℝ) + 2)) (D : ℝ) hC _ hs0 hsC
  · rw [hs]
    exact hy1
  · rw [hs]
    exact hy2
  · rw [hs]
    exact hb
  · rw [hs]
    exact hx4

end Mo326099Corrected

open OMA.S_mo_326099 Mo326099Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326099.main) := by
  intro hmain
  obtain ⟨C, hC, hb⟩ := hmain (1 / 2) (by norm_num)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (⌈(32 * C + 2) ^ 2⌉₊ + 4)
  exact p395_contra C hC p (p / 2) hp hpN (by omega) (by omega)
    (hb (p / 2) p (by omega) (by omega))
