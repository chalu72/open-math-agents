import OMAStatements.S_mo_404172

import Mathlib

/-!
# Evaluation of the exponential sum

Put K = k', c = h l', m = K / g; η = exp(2πi c / K) is a primitive K-th root of unity and the summand is η^a.
Writing a = s + g r with s < g, only s = b mod g survives and coprimality to K becomes coprimality to m, so
S = Σ_{r < m} [gcd(β + g r, m) = 1] η^(β + g r), which is m-periodic in r. If d = gcd(m, g) > 1, the shift
r ↦ r + m/d preserves the indicator and multiplies the summand by η^(g m / d) ≠ 1, so S = 0. If gcd(m, g) = 1
and a₀ = β + g t is divisible by m, the shift by t gives S = η^(a₀) Σ_{u < m, gcd(u, m) = 1} ω^u with ω = η^g a
primitive m-th root of unity, and this Ramanujan sum equals μ(m) (Möbius inversion and geometric sums).
Finally gcd(m, q) = 1 iff gcd(m, g) = 1.
-/

namespace Mo404172Corrected
open OMA.S_mo_404172 Polynomial

-- MODULE 1: finite sums over ranges (splitting, shifting, Icc to range)
theorem p439_split (G : ℕ → ℂ) (g m : ℕ) :
    ∑ a ∈ Finset.range (g * m), G a
      = ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range g, G (s + g * r) := by
  induction m with
  | zero => simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Nat.add_comm]

theorem p439_succ (T : ℕ → ℂ) (m : ℕ) (hT : T m = T 0) :
    ∑ r ∈ Finset.range m, T (r + 1) = ∑ r ∈ Finset.range m, T r := by
  have h1 := Finset.sum_range_succ T m
  have h2 := Finset.sum_range_succ' T m
  rw [h1, hT] at h2
  exact (add_right_cancel h2).symm

theorem p439_shift (T : ℕ → ℂ) (m : ℕ) (hT : ∀ r, T (r + m) = T r) (t : ℕ) :
    ∑ r ∈ Finset.range m, T (r + t) = ∑ r ∈ Finset.range m, T r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    have h := p439_succ (fun r => T (r + t)) m
      (by show T (m + t) = T (0 + t); rw [Nat.add_comm m t, hT, Nat.zero_add])
    rw [← h]
    exact Finset.sum_congr rfl (fun r _ => by rw [Nat.add_assoc, Nat.add_comm t 1])

theorem p439_icc (F : ℕ → ℂ) (K : ℕ) (hF : F K = F 0) :
    ∑ a ∈ Finset.Icc 1 K, F a = ∑ a ∈ Finset.range K, F a := by
  rw [← p439_succ F K hF]
  clear hF
  induction K with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]

-- MODULE 2: the Ramanujan sum c_m(1) = mu(m)
theorem p439_geom (ω : ℂ) (e : ℕ) (hω : IsPrimitiveRoot ω e) :
    ∑ r ∈ Finset.range e, ω ^ r = if e = 1 then 1 else 0 := by
  by_cases h1 : e = 1
  · subst h1
    rw [if_pos rfl, Finset.sum_range_one, pow_zero]
  · rw [if_neg h1]
    by_cases h0 : e = 0
    · subst h0
      rw [Finset.range_zero, Finset.sum_empty]
    · exact hω.geom_sum_eq_zero (by omega)

theorem p439_inner (ω : ℂ) (d e : ℕ) (hd : 0 < d) (hω : IsPrimitiveRoot ω (d * e)) :
    ∑ u ∈ Finset.range (d * e), (if d ∣ u then ω ^ u else 0) = if e = 1 then 1 else 0 := by
  have hp : IsPrimitiveRoot (ω ^ d) e := by
    have h := hω.pow_of_dvd (Nat.pos_iff_ne_zero.mp hd) (Nat.dvd_mul_right d e)
    rwa [Nat.mul_div_cancel_left e hd] at h
  rw [p439_split (fun u => if d ∣ u then ω ^ u else 0) d e, ← p439_geom (ω ^ d) e hp]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_eq_single 0]
  · show (if d ∣ 0 + d * r then ω ^ (0 + d * r) else 0) = (ω ^ d) ^ r
    rw [Nat.zero_add, if_pos (Nat.dvd_mul_right d r), pow_mul]
  · intro s hs hs0
    show (if d ∣ s + d * r then ω ^ (s + d * r) else 0) = 0
    rw [if_neg]
    intro hdiv
    have h1 : d ∣ s := (Nat.dvd_add_left (Nat.dvd_mul_right d r)).mp hdiv
    exact hs0 (Nat.eq_zero_of_dvd_of_lt h1 (Finset.mem_range.mp hs))
  · intro h0
    exact absurd (Finset.mem_range.mpr hd) h0

theorem p439_ind (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_zeta_mul_apply (R := ℂ)
    (f := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (x := n)
  rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply] at h
  rw [h]
  exact Finset.sum_congr rfl (fun d _ => ArithmeticFunction.intCoe_apply.symm)

theorem p439_ram (ω : ℂ) (m : ℕ) (hm : 0 < m) (hω : IsPrimitiveRoot ω m) :
    ∑ u ∈ Finset.range m, (if Nat.Coprime u m then ω ^ u else 0)
      = ((ArithmeticFunction.moebius m : ℤ) : ℂ) := by
  have h1 : ∀ u : ℕ, (if Nat.Coprime u m then ω ^ u else 0)
      = ∑ d ∈ m.divisors,
          (if d ∣ u then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ω ^ u else 0) := by
    intro u
    have h := p439_ind (Nat.gcd u m)
    have hdiv : (Nat.gcd u m).divisors = m.divisors.filter (fun d => d ∣ u) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨⟨h2, Nat.pos_iff_ne_zero.mp hm⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩
        exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right (Nat.pos_iff_ne_zero.mp hm)⟩
    rw [hdiv, Finset.sum_filter] at h
    have h3 : (if Nat.Coprime u m then ω ^ u else 0)
        = (if Nat.gcd u m = 1 then (1 : ℂ) else 0) * ω ^ u := by
      by_cases hc : Nat.gcd u m = 1
      · rw [if_pos hc, if_pos hc, one_mul]
      · rw [if_neg hc, if_neg hc, zero_mul]
    rw [h3, ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hc : d ∣ u
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, zero_mul]
  rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_comm]
  have h2 : ∀ d ∈ m.divisors,
      ∑ u ∈ Finset.range m,
          (if d ∣ u then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ω ^ u else 0)
        = if d = m then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro d hd
    obtain ⟨e, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right hm
    have h := p439_inner ω d e hd0 hω
    have e1 : ∑ u ∈ Finset.range (d * e),
          (if d ∣ u then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ω ^ u else 0)
        = ((ArithmeticFunction.moebius d : ℤ) : ℂ)
            * ∑ u ∈ Finset.range (d * e), (if d ∣ u then ω ^ u else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hc : d ∣ u
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, mul_zero]
    rw [e1, h]
    by_cases he : e = 1
    · subst he
      rw [if_pos rfl, Nat.mul_one, if_pos rfl, mul_one]
    · rw [if_neg he, mul_zero, if_neg]
      intro hde
      apply he
      refine Nat.eq_of_mul_eq_mul_left hd0 ?_
      rw [Nat.mul_one]
      exact hde.symm
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq',
    if_pos (Nat.mem_divisors_self m (Nat.pos_iff_ne_zero.mp hm))]

-- MODULE 3: reduction of S to a sum over r < m, the two cases, and the general form
theorem p439_red (η : ℂ) (g m K b : ℕ) (hK : K = g * m) (hg : 0 < g)
    (hη : IsPrimitiveRoot η K) (hb : Nat.Coprime b g) :
    ∑ a ∈ (Finset.Icc 1 K).filter (fun a => a.Coprime K ∧ a % g = b % g), η ^ a
      = ∑ r ∈ Finset.range m,
          (if Nat.Coprime (b % g + g * r) m then η ^ (b % g + g * r) else 0) := by
  subst hK
  rw [Finset.sum_filter,
    p439_icc (fun a => if a.Coprime (g * m) ∧ a % g = b % g then η ^ a else 0) (g * m) ?_,
    p439_split]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    have hβ : Nat.Coprime (b % g) g := by
      have h := Nat.gcd_rec g b
      rw [Nat.gcd_comm] at h
      exact h.symm.trans hb
    rw [Finset.sum_eq_single (b % g)]
    · show (if (b % g + g * r).Coprime (g * m) ∧ (b % g + g * r) % g = b % g
          then η ^ (b % g + g * r) else 0) = _
      have h2 : (b % g + g * r) % g = b % g := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      have h3 : Nat.Coprime (b % g + g * r) g :=
        (Nat.coprime_add_mul_left_left (b % g) g r).mpr hβ
      by_cases hc : Nat.Coprime (b % g + g * r) m
      · rw [if_pos hc, if_pos ⟨Nat.coprime_mul_iff_right.mpr ⟨h3, hc⟩, h2⟩]
      · rw [if_neg hc, if_neg (fun h => hc (Nat.coprime_mul_iff_right.mp h.1).2)]
    · intro s hs hsb
      show (if (s + g * r).Coprime (g * m) ∧ (s + g * r) % g = b % g
          then η ^ (s + g * r) else 0) = 0
      rw [if_neg]
      intro h
      apply hsb
      have h4 := h.2
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hs)] at h4
      exact h4
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt b hg)) h0
  · show (if (g * m).Coprime (g * m) ∧ (g * m) % g = b % g then η ^ (g * m) else 0)
      = (if Nat.Coprime 0 (g * m) ∧ 0 % g = b % g then η ^ 0 else 0)
    simp only [Nat.Coprime, Nat.gcd_self, Nat.gcd_zero_left, Nat.mul_mod_right, Nat.zero_mod,
      hη.pow_eq_one, pow_zero]

theorem p439_Hshift (η : ℂ) (g m β j j' : ℕ) (hj : g * j = m * j') (r : ℕ) :
    (if Nat.Coprime (β + g * (r + j)) m then η ^ (β + g * (r + j)) else 0)
      = η ^ (g * j) * (if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) := by
  have e1 : β + g * (r + j) = (β + g * r) + m * j' := by
    rw [Nat.mul_add, hj, Nat.add_assoc]
  have e2 : (β + g * r) + m * j' = (β + g * r) + g * j := by rw [hj]
  have hiff : Nat.Coprime (β + g * (r + j)) m ↔ Nat.Coprime (β + g * r) m := by
    rw [e1]
    exact Nat.coprime_add_mul_left_left _ _ _
  have e3 : η ^ (β + g * (r + j)) = η ^ (g * j) * η ^ (β + g * r) := by
    rw [e1, e2, pow_add, mul_comm]
  by_cases hc : Nat.Coprime (β + g * r) m
  · rw [if_pos hc, if_pos (hiff.mpr hc), e3]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h)), mul_zero]

theorem p439_Hper (η : ℂ) (g m β : ℕ) (hη : η ^ (g * m) = 1) (r : ℕ) :
    (if Nat.Coprime (β + g * (r + m)) m then η ^ (β + g * (r + m)) else 0)
      = (if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) := by
  rw [p439_Hshift η g m β m g (Nat.mul_comm g m) r, hη, one_mul]

theorem p439_caseA (η : ℂ) (g m β : ℕ) (hg : 0 < g) (hm : 0 < m)
    (hη : IsPrimitiveRoot η (g * m)) (hd : Nat.gcd m g ≠ 1) :
    ∑ r ∈ Finset.range m,
      (if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) = 0 := by
  obtain ⟨e, he⟩ := Nat.gcd_dvd_left m g
  obtain ⟨g', hg'⟩ := Nat.gcd_dvd_right m g
  have hd0 : Nat.gcd m g ≠ 0 := Nat.gcd_ne_zero_left (Nat.pos_iff_ne_zero.mp hm)
  have hd2 : 2 ≤ Nat.gcd m g := by omega
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, Nat.mul_zero] at he
      omega
    · exact h
  have hem : e < m := by nlinarith
  have hj : g * e = m * g' := by
    calc g * e = Nat.gcd m g * g' * e := by rw [← hg']
      _ = Nat.gcd m g * e * g' := by ring
      _ = m * g' := by rw [← he]
  have hsh := p439_shift
    (fun r => if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) m
    (fun r => p439_Hper η g m β hη.pow_eq_one r) e
  have hne : η ^ (g * e) ≠ 1 :=
    hη.pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hg he0))
      (Nat.mul_lt_mul_of_pos_left hem hg)
  have hsh2 : ∑ r ∈ Finset.range m,
        (if Nat.Coprime (β + g * (r + e)) m then η ^ (β + g * (r + e)) else 0)
      = η ^ (g * e) * ∑ r ∈ Finset.range m,
        (if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => p439_Hshift η g m β e g' hj r)
  have hkey : (1 - η ^ (g * e)) * ∑ r ∈ Finset.range m,
        (if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) = 0 := by
    rw [sub_mul, one_mul, ← hsh2]
    exact sub_eq_zero.mpr hsh.symm
  rcases mul_eq_zero.mp hkey with h | h
  · exact absurd (sub_eq_zero.mp h).symm hne
  · exact h

theorem p439_caseB (η : ℂ) (g m β a₀ : ℕ) (hg : 0 < g) (hm : 0 < m)
    (hη : IsPrimitiveRoot η (g * m)) (hd : Nat.gcd m g = 1)
    (h1 : a₀ % m = 0) (h2 : a₀ % g = β) :
    ∑ r ∈ Finset.range m,
      (if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0)
      = ((ArithmeticFunction.moebius m : ℤ) : ℂ) * η ^ a₀ := by
  have hp : IsPrimitiveRoot (η ^ g) m := by
    have h := hη.pow_of_dvd (Nat.pos_iff_ne_zero.mp hg) (Nat.dvd_mul_right g m)
    rwa [Nat.mul_div_cancel_left m hg] at h
  have ha : β + g * (a₀ / g) = a₀ := by
    rw [← h2]
    exact Nat.mod_add_div a₀ g
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero h1
  have hgm : Nat.Coprime g m := Nat.Coprime.symm hd
  have hsh := p439_shift
    (fun r => if Nat.Coprime (β + g * r) m then η ^ (β + g * r) else 0) m
    (fun r => p439_Hper η g m β hη.pow_eq_one r) (a₀ / g)
  rw [← hsh, ← p439_ram (η ^ g) m hm hp, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  show (if Nat.Coprime (β + g * (u + a₀ / g)) m then η ^ (β + g * (u + a₀ / g)) else 0)
    = (if Nat.Coprime u m then (η ^ g) ^ u else 0) * η ^ a₀
  have e1 : β + g * (u + a₀ / g) = g * u + a₀ := by
    calc β + g * (u + a₀ / g) = g * u + (β + g * (a₀ / g)) := by ring
      _ = g * u + a₀ := by rw [ha]
  have hiff : Nat.Coprime (β + g * (u + a₀ / g)) m ↔ Nat.Coprime u m := by
    rw [e1, hw, Nat.coprime_add_mul_left_left, Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hgm, h⟩⟩
  have e3 : η ^ (β + g * (u + a₀ / g)) = (η ^ g) ^ u * η ^ a₀ := by
    rw [e1, pow_add, pow_mul]
  by_cases hc : Nat.Coprime u m
  · rw [if_pos (hiff.mpr hc), if_pos hc, e3]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, zero_mul]

theorem p439_gen (K c q b : ℕ) (hK : 0 < K) (hb : b.Coprime q) (hc : c.Coprime K) :
    ((K / K.gcd q).gcd q ≠ 1 →
      ∑ a ∈ (Finset.Icc 1 K).filter (fun a => a.Coprime K ∧ a % K.gcd q = b % K.gcd q),
        Complex.exp (2 * Real.pi * Complex.I * ((c * a : ℕ) : ℂ) / (K : ℂ)) = 0) ∧
    ((K / K.gcd q).gcd q = 1 → ∀ a₀ : ℕ, a₀ % (K / K.gcd q) = 0 → a₀ % K.gcd q = b % K.gcd q →
      ∑ a ∈ (Finset.Icc 1 K).filter (fun a => a.Coprime K ∧ a % K.gcd q = b % K.gcd q),
        Complex.exp (2 * Real.pi * Complex.I * ((c * a : ℕ) : ℂ) / (K : ℂ))
      = ((ArithmeticFunction.moebius (K / K.gcd q) : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((c * a₀ : ℕ) : ℂ) / (K : ℂ))) := by
  have hgK : K.gcd q ∣ K := Nat.gcd_dvd_left K q
  have hg : 0 < K.gcd q := Nat.gcd_pos_of_pos_left q hK
  have hKgm : K = K.gcd q * (K / K.gcd q) := (Nat.mul_div_cancel' hgK).symm
  have hm : 0 < K / K.gcd q := Nat.div_pos (Nat.le_of_dvd hK hgK) hg
  have hmK : K / K.gcd q ∣ K := Dvd.intro_left _ hKgm.symm
  have hη : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ)) ^ c) K :=
    (Complex.isPrimitiveRoot_exp K (Nat.pos_iff_ne_zero.mp hK)).pow_of_coprime c hc
  have hη' : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ)) ^ c)
      (K.gcd q * (K / K.gcd q)) := by
    rw [← hKgm]
    exact hη
  have hterm : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((c * a : ℕ) : ℂ) / (K : ℂ))
      = (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ)) ^ c) ^ a := by
    intro a
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hbg : Nat.Coprime b (K.gcd q) := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right K q) hb
  have hS : ∑ a ∈ (Finset.Icc 1 K).filter (fun a => a.Coprime K ∧ a % K.gcd q = b % K.gcd q),
        Complex.exp (2 * Real.pi * Complex.I * ((c * a : ℕ) : ℂ) / (K : ℂ))
      = ∑ r ∈ Finset.range (K / K.gcd q),
          (if Nat.Coprime (b % K.gcd q + K.gcd q * r) (K / K.gcd q)
            then (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ)) ^ c)
              ^ (b % K.gcd q + K.gcd q * r) else 0) := by
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    exact p439_red _ (K.gcd q) (K / K.gcd q) K b hKgm hg hη hbg
  refine ⟨fun h1 => ?_, fun h1 a₀ h2 h3 => ?_⟩
  · rw [hS]
    refine p439_caseA _ _ _ _ hg hm hη' ?_
    intro h
    apply h1
    have h4 : (K / K.gcd q).gcd q ∣ K.gcd q :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hmK) (Nat.gcd_dvd_right _ _)
    have h5 : (K / K.gcd q).gcd q ∣ (K / K.gcd q).gcd (K.gcd q) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h4
    rw [h] at h5
    exact Nat.dvd_one.mp h5
  · rw [hS, hterm a₀]
    exact p439_caseB _ _ _ _ a₀ hg hm hη'
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right K q) h1) h2 h3

end Mo404172Corrected

open OMA.S_mo_404172 Mo404172Corrected Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk _ _ hb k' l' hc g S
  exact p439_gen (k / k.gcd l) (h * (l / k.gcd l)) q b
    (Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k l)) (Nat.gcd_pos_of_pos_left l hk)) hb hc
