import OMAStatements.S_mo_360463_c2

import Mathlib

/-!
# MathOverflow 360463: the dual Steenrod coaction on the Newton classes z_(2^j - 1)

With generating series over the tensor product (characteristic 2), the Newton recurrence and the definition of rho give
ξ·ρ(Y) = t·Y(ξ); the coefficient of t^(2^j), the Frobenius relation z_(2m) = z_m² and the recurrence of the conjugates
give the formula.
-/

namespace MO360463Corrected
open OMA.S_mo_360463_c2
open scoped TensorProduct

section P102Core
variable {R : Type*} [CommRing R]

noncomputable def p102ev (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if 2 ∣ n then PowerSeries.coeff n f else 0

def p102IsEv (f : PowerSeries R) : Prop := ∀ n, ¬ 2 ∣ n → PowerSeries.coeff n f = 0

noncomputable def p102xs (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun m => ∑ i ∈ Finset.range (m + 1), if 2 ^ i = m then x i else 0

lemma p102_coeff_ev (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (p102ev f) = if 2 ∣ n then PowerSeries.coeff n f else 0 :=
  PowerSeries.coeff_mk _ _

lemma p102_isEv_ev (f : PowerSeries R) : p102IsEv (p102ev f) := fun n hn => by
  rw [p102_coeff_ev, if_neg hn]

lemma p102_ev_of_isEv {f : PowerSeries R} (hf : p102IsEv f) : p102ev f = f := by
  ext n
  rw [p102_coeff_ev]
  split_ifs with h
  · rfl
  · exact (hf n h).symm

lemma p102_ev_add (f g : PowerSeries R) : p102ev (f + g) = p102ev f + p102ev g := by
  ext n
  simp only [p102_coeff_ev, map_add]
  split_ifs <;> simp

lemma p102_odd_coeff (g : PowerSeries R) (n : ℕ) (hn : ¬ 2 ∣ n) :
    PowerSeries.coeff n g = PowerSeries.coeff n (g - p102ev g) := by
  rw [map_sub, p102_coeff_ev, if_neg hn, sub_zero]

lemma p102_ev_mul {f h : PowerSeries R} (hh : p102IsEv h) :
    p102ev (f * h) = p102ev f * h := by
  ext n
  rw [p102_coeff_ev, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  split_ifs with hn
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [p102_coeff_ev]
    by_cases h2 : 2 ∣ p.2
    · rw [if_pos (by omega)]
    · rw [hh _ h2, mul_zero, mul_zero]
  · symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [p102_coeff_ev]
    by_cases h2 : 2 ∣ p.2
    · rw [if_neg (by omega), zero_mul]
    · rw [hh _ h2, mul_zero]

lemma p102_ev_X_mul (f : PowerSeries R) :
    p102ev (PowerSeries.X * f) = PowerSeries.X * (f - p102ev f) := by
  ext n
  rw [p102_coeff_ev]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, map_sub, p102_coeff_ev]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp
    · omega

lemma p102_isEv_X_mul_od (f : PowerSeries R) :
    p102IsEv (PowerSeries.X * (f - p102ev f)) := by
  intro n hn
  rcases n with _ | n
  · omega
  · rw [PowerSeries.coeff_succ_X_mul, map_sub, p102_coeff_ev, if_pos (by omega), sub_self]

lemma p102_xs_const (x : ℕ → R) : PowerSeries.coeff 0 (p102xs x) = 0 := by
  rw [p102xs, PowerSeries.coeff_mk, Finset.sum_range_one, if_neg (by norm_num)]

lemma p102_hasSubst (x : ℕ → R) : PowerSeries.HasSubst (p102xs x) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact p102_xs_const x)

lemma p102_xs_odd (x : ℕ → R) (hx : x 0 = 1) :
    p102xs x - p102ev (p102xs x) = PowerSeries.X := by
  ext n
  rw [map_sub, p102_coeff_ev, PowerSeries.coeff_X]
  split_ifs with h1 h2 h2
  · omega
  · rw [sub_self]
  · subst h2
    rw [sub_zero, p102xs, PowerSeries.coeff_mk]
    simp [Finset.sum_range_succ, hx]
  · rw [sub_zero, p102xs, PowerSeries.coeff_mk]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h3
    rcases Nat.eq_zero_or_pos i with h4 | h4
    · subst h4
      exact h2 (by simpa using h3.symm)
    · exact h1 (h3 ▸ dvd_pow_self 2 (by omega))

lemma p102_xs_pow_lt (x : ℕ → R) (d n : ℕ) (h : n < d) :
    PowerSeries.coeff n ((p102xs x) ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, p102_xs_const, zero_mul]
    · rw [ih p.2 (by omega), mul_zero]

lemma p102_xs_pow0 (x : ℕ → R) (d : ℕ) :
    PowerSeries.coeff 0 ((p102xs x) ^ d) = if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · simp
  · rw [p102_xs_pow_lt x _ _ (by omega), if_neg (by omega)]

variable [CharP R 2]

lemma p102_frob (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (f ^ 2) = if 2 ∣ m then PowerSeries.coeff (m / 2) f ^ 2 else 0 := by
  rw [pow_two, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self m),
    ← Polynomial.coe_mul, Polynomial.coeff_coe, ← pow_two,
    ← Polynomial.map_frobenius_expand, Polynomial.coeff_map, Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [frobenius_def, PowerSeries.coeff_trunc, if_pos (by omega)]
  · exact map_zero _

lemma p102_isEv_sq (f : PowerSeries R) : p102IsEv (f ^ 2) := fun n hn => by
  rw [p102_frob, if_neg hn]

lemma p102_E (x : ℕ → R) (hx : x 0 = 1) (j d : ℕ) :
    PowerSeries.coeff (2 ^ j - 1) ((p102xs x) ^ d) = if d = 2 ^ j - 1 then 1 else 0 := by
  induction j generalizing d with
  | zero => simpa using p102_xs_pow0 x d
  | succ j ih =>
    have h0 := Nat.one_le_two_pow (n := j)
    have h1 : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by rw [pow_succ]; omega
    rw [h1]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [pow_mul', p102_isEv_sq _ _ (by omega), if_neg (by omega)]
    · rw [pow_succ, pow_mul', mul_comm ((p102xs x ^ k) ^ 2), p102_odd_coeff _ _ (by omega),
        p102_ev_mul (p102_isEv_sq _), ← sub_mul, p102_xs_odd x hx,
        PowerSeries.coeff_succ_X_mul, p102_frob, if_pos (by omega),
        show 2 * (2 ^ j - 1) / 2 = 2 ^ j - 1 by omega, ih]
      split_ifs with h2 h3 h3
      · simp
      · omega
      · omega
      · simp

lemma p102_isEv_subst (x : ℕ → R) {g : PowerSeries R} (hg : p102IsEv g) :
    p102IsEv (PowerSeries.subst (p102xs x) g) := by
  intro n hn
  rw [PowerSeries.coeff_subst' (p102_hasSubst x)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [pow_mul', p102_isEv_sq _ n hn, smul_zero]
  · rw [hg _ (by omega), zero_smul]

end P102Core
section P102Core2
variable {R : Type*} [CommRing R] [CharP R 2]

lemma p102_subst_unit (x : ℕ → R) {β : PowerSeries R} (h : PowerSeries.coeff 0 β = 1) :
    IsUnit (PowerSeries.subst (p102xs x) β) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (p102_hasSubst x), finsum_eq_single _ 0]
  · rw [pow_zero, h, PowerSeries.coeff_one, if_pos rfl, smul_eq_mul, mul_one]
    exact isUnit_one
  · intro d hd
    rw [p102_xs_pow0, if_neg hd, smul_zero]

lemma p102_K (x : ℕ → R) (hx : x 0 = 1) (β Y βt Yt : PowerSeries R)
    (hβ : PowerSeries.coeff 0 β = 1)
    (hY : Y * β = p102ev β) (hYt : Yt * βt = p102ev βt)
    (hC : PowerSeries.X * βt = PowerSeries.subst (p102xs x) (PowerSeries.X * β)) :
    p102xs x * Yt = PowerSeries.X * PowerSeries.subst (p102xs x) Y := by
  have ha := p102_hasSubst x
  have hsX : PowerSeries.subst (p102xs x) (PowerSeries.X : PowerSeries R) = p102xs x :=
    PowerSeries.subst_X ha
  have hxo := p102_xs_odd x hx
  have h1 : PowerSeries.X * p102ev βt =
      PowerSeries.X * PowerSeries.subst (p102xs x) (p102ev β) := by
    have e1 : PowerSeries.X * p102ev βt =
        PowerSeries.X * βt - p102ev (PowerSeries.X * βt) := by
      rw [p102_ev_X_mul]; ring
    have e2 : PowerSeries.X * β =
        PowerSeries.X * p102ev β + PowerSeries.X * (β - p102ev β) := by ring
    rw [e1, hC, e2, PowerSeries.subst_add ha, p102_ev_add, PowerSeries.subst_mul ha, hsX,
      p102_ev_of_isEv (p102_isEv_subst x (p102_isEv_X_mul_od β)),
      p102_ev_mul (p102_isEv_subst x (p102_isEv_ev β))]
    linear_combination (PowerSeries.subst (p102xs x) (p102ev β)) * hxo
  have h2 : Yt * (PowerSeries.X * βt) = PowerSeries.X * PowerSeries.subst (p102xs x) Y *
      PowerSeries.subst (p102xs x) β := by
    rw [mul_left_comm, hYt, h1, ← hY, PowerSeries.subst_mul ha]
    ring
  rw [hC, PowerSeries.subst_mul ha, hsX] at h2
  have h3 : (p102xs x * Yt) * PowerSeries.subst (p102xs x) β =
      (PowerSeries.X * PowerSeries.subst (p102xs x) Y) * PowerSeries.subst (p102xs x) β := by
    rw [← h2]; ring
  exact (p102_subst_unit x hβ).mul_left_inj.mp h3

lemma p102_coeff_xs_mul (x : ℕ → R) (c : PowerSeries R) (j : ℕ) :
    PowerSeries.coeff (2 ^ j) (p102xs x * c) =
      ∑ l ∈ Finset.range (j + 1), x l * PowerSeries.coeff (2 ^ j - 2 ^ l) c := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [p102xs, PowerSeries.coeff_mk, Finset.sum_mul, ite_mul, zero_mul]
  have e : ∀ k ∈ Finset.range (2 ^ j + 1),
      (∑ i ∈ Finset.range (k + 1),
        if 2 ^ i = k then x i * PowerSeries.coeff (2 ^ j - k) c else 0) =
      ∑ i ∈ Finset.range (2 ^ j + 1),
        if 2 ^ i = k then x i * PowerSeries.coeff (2 ^ j - k) c else 0 := by
    intro k hk
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_range] at hi hk ⊢
      omega
    · intro i _ hi
      simp only [Finset.mem_range] at hi
      rw [if_neg]
      have := Nat.lt_two_pow_self (n := i)
      omega
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h2⟩
    by_contra h3
    have h4 : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h4
    omega
  · intro h
    have h4 : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.lt_two_pow_self (n := i)
    omega

lemma p102_inv (x ζ W V : ℕ → R) (hx : x 0 = 1) (hζ0 : ζ 0 = 1)
    (hζ : ∀ s, ∑ i ∈ Finset.range (s + 2), ζ i * x (s + 1 - i) ^ (2 ^ i) = 0)
    (hI : ∀ j, ∑ l ∈ Finset.range (j + 1), x l * W (j - l) ^ (2 ^ l) = V j) (j : ℕ) :
    W j = ∑ i ∈ Finset.range (j + 1), ζ i * V (j - i) ^ (2 ^ i) := by
  have e1 : ∀ i ∈ Finset.range (j + 1), ζ i * V (j - i) ^ (2 ^ i) =
      ∑ l ∈ Finset.range (j + 1 - i),
        ζ i * x l ^ (2 ^ i) * W (j - i - l) ^ (2 ^ (i + l)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← hI, sum_pow_char_pow, Finset.mul_sum, show j - i + 1 = j + 1 - i by omega]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_pow, ← pow_mul, ← pow_add, add_comm l i]
    ring
  rw [Finset.sum_congr rfl e1,
    ← Finset.sum_range_diag_flip (j + 1)
      (fun i l => ζ i * x l ^ (2 ^ i) * W (j - i - l) ^ (2 ^ (i + l))),
    Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [hx, hζ0]
  · intro s hs
    rw [Finset.mem_range] at hs
    have e2 : ∀ i ∈ Finset.range (s + 1 + 1),
        ζ i * x (s + 1 - i) ^ (2 ^ i) * W (j - i - (s + 1 - i)) ^ (2 ^ (i + (s + 1 - i))) =
        ζ i * x (s + 1 - i) ^ (2 ^ i) * W (j - (s + 1)) ^ (2 ^ (s + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show j - i - (s + 1 - i) = j - (s + 1) by omega, show i + (s + 1 - i) = s + 1 by omega]
    rw [Finset.sum_congr rfl e2, ← Finset.sum_mul, hζ s, zero_mul]

end P102Core2

lemma p102_z_zero : z 0 = 1 := by rw [z]

lemma p102_z_succ (m : ℕ) : z (m + 1) = (↑(m + 1) : HomologyMO) * b (m + 1) +
    ∑ k : Fin m, b (m - k.val) * z (k.val + 1) := by rw [z]

lemma p102_newton (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), b (n - k) * z k = if 2 ∣ n then b n else 0 := by
  have h2 : (2 : HomologyMO) = 0 := CharP.cast_eq_zero HomologyMO 2
  rcases n with _ | m
  · simp [b, p102_z_zero]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', p102_z_succ m,
      Fin.sum_univ_eq_sum_range (fun k => b (m - k) * z (k + 1)) m]
    simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.sub_zero, p102_z_zero]
    generalize (∑ k ∈ Finset.range m, b (m - k) * z (k + 1)) = S
    have hb0 : b 0 = 1 := rfl
    rw [hb0]
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [if_neg (by omega)]
      push_cast
      linear_combination (S + ((q : HomologyMO) + 1) * b (2 * q + 1)) * h2
    · rw [if_pos (by omega)]
      push_cast
      linear_combination (S + ((q : HomologyMO) + 1) * b (2 * q + 1 + 1)) * h2

noncomputable def p102B {S : Type*} [CommRing S] (φ : HomologyMO →+* S) : PowerSeries S :=
  PowerSeries.mk fun n => φ (b n)

noncomputable def p102Y {S : Type*} [CommRing S] (φ : HomologyMO →+* S) : PowerSeries S :=
  PowerSeries.mk fun n => φ (z n)

lemma p102_newton_series {S : Type*} [CommRing S] (φ : HomologyMO →+* S) :
    p102Y φ * p102B φ = p102ev (p102B φ) := by
  ext n
  rw [PowerSeries.coeff_mul, p102_coeff_ev, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [p102Y, p102B, PowerSeries.coeff_mk]
  rw [show (if 2 ∣ n then φ (b n) else 0) = φ (if 2 ∣ n then b n else 0) by
    split_ifs <;> simp, ← p102_newton, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, mul_comm]

lemma p102_B_unit {S : Type*} [CommRing S] (φ : HomologyMO →+* S) :
    PowerSeries.coeff 0 (p102B φ) = 1 := by
  rw [p102B, PowerSeries.coeff_mk]
  exact map_one φ

lemma p102_z_double (m : ℕ) : z (2 * m) = z m ^ 2 := by
  have hN := p102_newton_series (RingHom.id HomologyMO)
  have hu : IsUnit (p102B (RingHom.id HomologyMO)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      p102_B_unit]
    exact isUnit_one
  have h1 : p102ev (p102Y (RingHom.id HomologyMO)) * p102B (RingHom.id HomologyMO) ^ 2 =
      p102Y (RingHom.id HomologyMO) ^ 2 * p102B (RingHom.id HomologyMO) ^ 2 := by
    rw [← p102_ev_mul (p102_isEv_sq _),
      show p102Y (RingHom.id HomologyMO) * p102B (RingHom.id HomologyMO) ^ 2 =
        p102B (RingHom.id HomologyMO) * p102ev (p102B (RingHom.id HomologyMO)) by
          rw [← hN]; ring,
      p102_ev_mul (p102_isEv_ev _), ← hN]
    ring
  have h2 := (hu.pow 2).mul_left_inj.mp h1
  have h3 := congrArg (PowerSeries.coeff (2 * m)) h2
  rw [p102_coeff_ev, if_pos (by omega), p102_frob, if_pos (by omega),
    show 2 * m / 2 = m by omega] at h3
  simpa [p102Y] using h3

lemma p102_z_pow (l m : ℕ) : z (2 ^ l * m) = z m ^ (2 ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show 2 ^ (l + 1) * m = 2 * (2 ^ l * m) by ring, p102_z_double, ih, ← pow_mul,
      pow_succ]
noncomputable def p102iL : DualSteenrod →ₐ[F₂] DualSteenrod ⊗[F₂] HomologyMO :=
  Algebra.TensorProduct.includeLeft

noncomputable def p102iR : HomologyMO →ₐ[F₂] DualSteenrod ⊗[F₂] HomologyMO :=
  Algebra.TensorProduct.includeRight

noncomputable def p102iRH : HomologyMO →+* DualSteenrod ⊗[F₂] HomologyMO := p102iR.toRingHom

noncomputable def p102rhoH : HomologyMO →+* DualSteenrod ⊗[F₂] HomologyMO := rho.toRingHom

lemma p102iRH_apply (a : HomologyMO) : p102iRH a = p102iR a := rfl

lemma p102rhoH_apply (a : HomologyMO) : p102rhoH a = rho a := rfl

lemma p102_charP : CharP (DualSteenrod ⊗[F₂] HomologyMO) 2 := by
  haveI : Nontrivial (DualSteenrod ⊗[F₂] HomologyMO) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left (R := F₂)
      (A := DualSteenrod) (B := HomologyMO) (algebraMap F₂ HomologyMO).injective
  exact charP_of_injective_algebraMap (algebraMap F₂ _).injective 2

lemma p102_map_xiSeries :
    PowerSeries.map p102iL.toRingHom xiSeries = p102xs (fun i => p102iL (xi i)) := by
  ext n
  simp [xiSeries, p102xs, PowerSeries.coeff_map, map_sum, apply_ite]

lemma p102_rho_b (n : ℕ) : rho (b n) = ∑ s ∈ Finset.range (n + 1),
    PowerSeries.coeff (n + 1) (p102xs (fun i => p102iL (xi i)) ^ (s + 1)) * p102iR (b s) := by
  rcases n with _ | m
  · rw [Finset.sum_range_one, zero_add, pow_one, p102xs, PowerSeries.coeff_mk]
    simp [Finset.sum_range_succ, b, xi]
  · rw [show b (m + 1) = MvPolynomial.X m from rfl]
    unfold rho
    rw [MvPolynomial.aeval_X]
    apply Finset.sum_congr rfl
    intro s _
    rw [← p102_map_xiSeries, ← map_pow, PowerSeries.coeff_map]
    simp [p102iL, p102iR, Algebra.TensorProduct.tmul_mul_tmul]

lemma p102_hC : PowerSeries.X * p102B p102rhoH =
    PowerSeries.subst (p102xs (fun i => p102iL (xi i))) (PowerSeries.X * p102B p102iRH) := by
  ext n
  rw [PowerSeries.coeff_subst' (p102_hasSubst _)]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    rcases d with _ | d
    · rw [PowerSeries.coeff_zero_X_mul, zero_smul]
    · rw [p102_xs_pow0, if_neg (by omega), smul_zero]
  · rw [PowerSeries.coeff_succ_X_mul,
      finsum_eq_sum_of_support_subset (s := Finset.range (n + 2))]
    · rw [Finset.sum_range_succ', PowerSeries.coeff_zero_X_mul, zero_smul, add_zero]
      simp only [PowerSeries.coeff_succ_X_mul, p102B, PowerSeries.coeff_mk, smul_eq_mul,
        p102rhoH_apply, p102iRH_apply]
      rw [p102_rho_b]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_comm]
    · intro d hd
      rw [Function.mem_support] at hd
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hd (by rw [p102_xs_pow_lt _ _ _ (by omega), smul_zero])

lemma p102_coeff_X_mul_pos {S : Type*} [CommRing S] (f : PowerSeries S) (n : ℕ) (h : 0 < n) :
    PowerSeries.coeff n (PowerSeries.X * f) = PowerSeries.coeff (n - 1) f := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul, Nat.add_sub_cancel]

lemma p102_main (j : ℕ) : rho (z (2 ^ j - 1)) = ∑ i ∈ Finset.range (j + 1),
    p102iL (zeta i) * p102iR (z (2 ^ (j - i) - 1)) ^ (2 ^ i) := by
  haveI := p102_charP
  have hx : (fun i => p102iL (xi i)) 0 = 1 := by
    show p102iL (xi 0) = 1
    rw [show xi 0 = 1 from rfl, map_one]
  have hK := p102_K (fun i => p102iL (xi i)) hx (p102B p102iRH) (p102Y p102iRH)
    (p102B p102rhoH) (p102Y p102rhoH)
    (p102_B_unit _) (p102_newton_series _) (p102_newton_series _) p102_hC
  have hI : ∀ j, ∑ l ∈ Finset.range (j + 1),
      p102iL (xi l) * (rho (z (2 ^ (j - l) - 1))) ^ (2 ^ l) = p102iR (z (2 ^ j - 1)) := by
    intro j
    have h1 := congrArg (PowerSeries.coeff (2 ^ j)) hK
    rw [p102_coeff_xs_mul, p102_coeff_X_mul_pos _ _ (Nat.two_pow_pos j),
      PowerSeries.coeff_subst' (p102_hasSubst _), finsum_eq_single _ (2 ^ j - 1)] at h1
    · rw [p102_E _ hx, if_pos rfl, smul_eq_mul, mul_one] at h1
      simp only [p102Y, PowerSeries.coeff_mk, p102rhoH_apply, p102iRH_apply] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show 2 ^ j - 2 ^ l = 2 ^ l * (2 ^ (j - l) - 1) by
        rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' (by omega)], p102_z_pow, map_pow]
    · intro d hd
      rw [p102_E _ hx, if_neg hd, smul_zero]
  have hζ : ∀ s, ∑ i ∈ Finset.range (s + 2),
      p102iL (zeta i) * (fun i => p102iL (xi i)) (s + 1 - i) ^ (2 ^ i) = 0 := by
    intro s
    have h2 : (2 : DualSteenrod) = 0 := CharP.cast_eq_zero DualSteenrod 2
    have hz : zeta (s + 1) = ∑ i ∈ Finset.range (s + 1), zeta i * xi (s + 1 - i) ^ (2 ^ i) := by
      rw [zeta, Fin.sum_univ_eq_sum_range (fun i => zeta i * xi (s + 1 - i) ^ (2 ^ i)) (s + 1)]
    simp only [← map_pow, ← map_mul, ← map_sum]
    rw [Finset.sum_range_succ, ← hz, Nat.sub_self, show xi 0 = 1 from rfl, one_pow, mul_one,
      ← two_mul, h2, zero_mul, map_zero]
  have hζ0 : p102iL (zeta 0) = 1 := by
    rw [show zeta 0 = 1 by rw [zeta], map_one]
  exact p102_inv (fun i => p102iL (xi i)) (fun i => p102iL (zeta i))
    (fun k => rho (z (2 ^ k - 1))) (fun k => p102iR (z (2 ^ k - 1))) hx hζ0 hζ hI j

end MO360463Corrected

open scoped TensorProduct in
open OMA.S_mo_360463_c2 MO360463Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_360463_c2.main := by
  intro j
  rw [p102_main]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_pow]
  simp [p102iL, p102iR, Algebra.TensorProduct.tmul_mul_tmul]
