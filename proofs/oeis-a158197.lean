import OMAStatements.S_oeis_a158197

import Mathlib

/-!
# A158197: both of Mathar's recurrences

From the hypotheses: 2X(25X − 4)·G = 4X − 1 + (1 − 10X)·S. Differentiating S² = 1 − 4X gives (n+1) s(n+1) = (4n − 2) s(n) for the
coefficients of S. The coefficient of X^(m+2) in the closed form gives 50 g(m) − 8 g(m+1) = s(m+2) − 10 s(m+1). Both recurrences
are then linear combinations of instances of these two relations.
-/

namespace OeisA158197Corrected
open OMA.S_oeis_a158197 PowerSeries

theorem p511_closed (S c G : PowerSeries ℚ) (h1 : S ^ 2 = 1 - 4 * PowerSeries.X)
    (h3 : 2 * PowerSeries.X * c = 1 - S)
    (h4 : G * (1 - 4 * PowerSeries.X * c ^ 2) = 1 - PowerSeries.X ^ 2 * c ^ 4) :
    2 * PowerSeries.X * (25 * PowerSeries.X - 4) * G = 4 * PowerSeries.X - 1 + (1 - 10 * PowerSeries.X) * S := by
  have hA : 4 * PowerSeries.X ^ 2 * c ^ 2 = 2 - 4 * PowerSeries.X - 2 * S := by
    linear_combination (2 * PowerSeries.X * c + 1 - S) * h3 + h1
  have hB : 16 * PowerSeries.X ^ 4 * c ^ 4
      = 8 * (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 - (1 - 2 * PowerSeries.X) * S) := by
    linear_combination (4 * PowerSeries.X ^ 2 * c ^ 2 + 2 - 4 * PowerSeries.X - 2 * S) * hA + 4 * h1
  have h5 : 16 * PowerSeries.X ^ 3 * (5 * PowerSeries.X - 2 + 2 * S) * G
      = 8 * PowerSeries.X ^ 2 * (4 * PowerSeries.X - 1 + (1 - 2 * PowerSeries.X) * S) := by
    linear_combination 16 * PowerSeries.X ^ 4 * h4 + 16 * PowerSeries.X ^ 3 * G * hA - PowerSeries.X ^ 2 * hB
  have h6 : PowerSeries.X ^ 3 * (16 * (2 * PowerSeries.X * (25 * PowerSeries.X - 4) * G))
      = PowerSeries.X ^ 3 * (16 * (4 * PowerSeries.X - 1 + (1 - 10 * PowerSeries.X) * S)) := by
    linear_combination 2 * (5 * PowerSeries.X - 2 - 2 * S) * h5
      + (128 * PowerSeries.X ^ 3 * G - 32 * PowerSeries.X ^ 2 * (1 - 2 * PowerSeries.X)) * h1
  have hX : (PowerSeries.X : PowerSeries ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 PowerSeries.X_ne_zero
  have h16 : (16 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.coeff 0) h
    rw [show (16 : PowerSeries ℚ) = PowerSeries.C (16 : ℚ) from (map_ofNat PowerSeries.C 16).symm,
      PowerSeries.coeff_C, if_pos rfl, map_zero] at h'
    norm_num only at h'
  exact mul_left_cancel₀ h16 (mul_left_cancel₀ hX h6)

theorem p511_srec (S : PowerSeries ℚ) (h1 : S ^ 2 = 1 - 4 * PowerSeries.X) (n : ℕ) :
    ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) S = (4 * (n : ℚ) - 2) * PowerSeries.coeff n S := by
  have h1' : S * S = 1 - PowerSeries.C (4 : ℚ) * PowerSeries.X := by
    rw [map_ofNat PowerSeries.C 4]
    linear_combination h1
  have hD := congrArg (PowerSeries.derivative ℚ) h1'
  rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, PowerSeries.derivative_X,
    PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_one, zero_sub] at hD
  have hd : PowerSeries.C (2 : ℚ) * PowerSeries.derivative ℚ S
      = PowerSeries.X * (PowerSeries.C (8 : ℚ) * PowerSeries.derivative ℚ S) - PowerSeries.C (4 : ℚ) * S := by
    rw [map_ofNat PowerSeries.C 4] at hD
    rw [map_ofNat PowerSeries.C 2, map_ofNat PowerSeries.C 8, map_ofNat PowerSeries.C 4]
    linear_combination S * hD - 2 * PowerSeries.derivative ℚ S * h1
  have hc := congrArg (PowerSeries.coeff n) hd
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at hc
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul] at hc
    push_cast
    linear_combination (1 / 2 : ℚ) * hc
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at hc
    push_cast at hc ⊢
    linear_combination (1 / 2 : ℚ) * hc

theorem p511_krec (S G : PowerSeries ℚ)
    (hK : 2 * PowerSeries.X * (25 * PowerSeries.X - 4) * G
      = 4 * PowerSeries.X - 1 + (1 - 10 * PowerSeries.X) * S) (m : ℕ) :
    50 * PowerSeries.coeff m G - 8 * PowerSeries.coeff (m + 1) G
      = PowerSeries.coeff (m + 2) S - 10 * PowerSeries.coeff (m + 1) S := by
  have hE : PowerSeries.X * (PowerSeries.X * (PowerSeries.C (50 : ℚ) * G) - PowerSeries.C (8 : ℚ) * G
      - PowerSeries.C (4 : ℚ) + PowerSeries.C (10 : ℚ) * S) = S - PowerSeries.C (1 : ℚ) := by
    rw [map_ofNat PowerSeries.C 50, map_ofNat PowerSeries.C 8, map_ofNat PowerSeries.C 4,
      map_ofNat PowerSeries.C 10, map_one]
    linear_combination hK
  have hc := congrArg (PowerSeries.coeff (m + 1 + 1)) hE
  rw [PowerSeries.coeff_succ_X_mul, map_add, map_sub, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
    PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m), if_neg (Nat.succ_ne_zero (m + 1))] at hc
  linear_combination hc

theorem p511_rec1 (g s : ℕ → ℚ) (hs : ∀ n : ℕ, ((n : ℚ) + 1) * s (n + 1) = (4 * (n : ℚ) - 2) * s n)
    (hk : ∀ m : ℕ, 50 * g m - 8 * g (m + 1) = s (m + 2) - 10 * s (m + 1)) (m : ℕ) :
    (4 + 4 * ((m : ℚ) + 3)) * g (m + 3) + (23 - 81 * ((m : ℚ) + 3)) * g (m + 2) +
      (-700 + 510 * ((m : ℚ) + 3)) * g (m + 1) + (2500 - 1000 * ((m : ℚ) + 3)) * g m = 0 := by
  have e1 := hs (m + 1)
  have e2 := hs (m + 2)
  have e3 := hs (m + 3)
  have k0 := hk m
  have k1 := hk (m + 1)
  have k2 := hk (m + 2)
  push_cast at e1 e2 e3
  linear_combination (-(10 + 20 * (m : ℚ))) * k0 + (15 + 7 * (m : ℚ)) * k1 - (((m : ℚ) + 4) / 2) * k2
    - (1 / 2 : ℚ) * e3 + 10 * e2 - 50 * e1

theorem p511_rec2 (g s : ℕ → ℚ) (hs : ∀ n : ℕ, ((n : ℚ) + 1) * s (n + 1) = (4 * (n : ℚ) - 2) * s n)
    (hk : ∀ m : ℕ, 50 * g m - 8 * g (m + 1) = s (m + 2) - 10 * s (m + 1)) (m : ℕ) :
    4 * (((m : ℚ) + 2) + 1) ^ 2 * g (m + 2) + (-41 * ((m : ℚ) + 2) ^ 2 - 58 * ((m : ℚ) + 2) + 23) * g (m + 1) +
      50 * (((m : ℚ) + 2) + 2) * (2 * ((m : ℚ) + 2) - 3) * g m = 0 := by
  have e1 := hs (m + 1)
  have e2 := hs (m + 2)
  have k0 := hk m
  have k1 := hk (m + 1)
  push_cast at e1 e2
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h23 : ((m : ℚ) + 2) * ((m : ℚ) + 3) ≠ 0 := by positivity
  have hz : ((m : ℚ) + 2) * ((m : ℚ) + 3) * (4 * (((m : ℚ) + 2) + 1) ^ 2 * g (m + 2)
      + (-41 * ((m : ℚ) + 2) ^ 2 - 58 * ((m : ℚ) + 2) + 23) * g (m + 1)
      + 50 * (((m : ℚ) + 2) + 2) * (2 * ((m : ℚ) + 2) - 3) * g m) = 0 := by
    linear_combination (((m : ℚ) + 2) * ((m : ℚ) + 3) * ((m : ℚ) + 4) * (2 * (m : ℚ) + 1)) * k0
      - ((1 / 2 : ℚ) * ((m : ℚ) + 2) * ((m : ℚ) + 3) ^ 3) * k1
      - ((1 / 2 : ℚ) * ((m : ℚ) + 2) * ((m : ℚ) + 3) ^ 2) * e2
      + (5 * ((m : ℚ) + 2) * ((m : ℚ) + 3) * ((m : ℚ) + 4)) * e1
  exact (mul_eq_zero.mp hz).resolve_left h23

end OeisA158197Corrected

open OMA.S_oeis_a158197 OeisA158197Corrected PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a158197.main := by
  refine ⟨?_, ?_⟩
  · intro S c G h1 _ h3 h4 n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    have h := p511_rec1 (fun i => PowerSeries.coeff i G) (fun i => PowerSeries.coeff i S)
      (p511_srec S h1) (p511_krec S G (p511_closed S c G h1 h3 h4)) m
    beta_reduce at h
    rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl]
    push_cast
    linear_combination h
  · intro S c G h1 _ h3 h4 n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have h := p511_rec2 (fun i => PowerSeries.coeff i G) (fun i => PowerSeries.coeff i S)
      (p511_srec S h1) (p511_krec S G (p511_closed S c G h1 h3 h4)) m
    beta_reduce at h
    rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
    push_cast
    linear_combination h
