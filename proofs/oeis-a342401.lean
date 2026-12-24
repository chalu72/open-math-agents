import OMAStatements.S_oeis_a342401

import Mathlib

/-!
# OEIS A342401, comment on A119347: the records are the highly abundant numbers without 3 and 10

σ = sum of divisors. n is practical if every x ≤ σ(n) is a sum of distinct divisors of n; then subSums n = σ(n) + 1, and
subSums n ≤ σ(n) + 1 always.

1. If for every factorisation n = m·p·t (p prime, the primes of m below p, the primes of t at least p) one has
   p ≤ σ(m) + 1, then n is practical (step: M practical, p ∤ M, p ≤ σ(M) + 1 give M·p^a practical).
2. If some factorisation has p > σ(m) + 1 and N < m·p has all primes below p and σ(N) ≥ σ(m)(p + 1), then
   σ(N·t) ≥ σ(n) with N·t < n, so n is not highly abundant. Choices: N = p − 1 for m = 1, p ≥ 5; N = m(p − 1) when m is
   not a power of 2; N = 3m⌊(p − 1)/3⌋ for m = 2^e, p ≥ 7; the cases p = 3 (m = 1) and p = 5 (m = 2) are treated through
   9 → 8, 50 → 48 or the next prime of t. Only n = 3 and n = 10 remain.
3. Hence every highly abundant number other than 3 and 10 is practical, and the two sets of records coincide.
-/

namespace OeisA342401Corrected
open OMA.S_oeis_a342401 OMA.S_oeis_a342401

def a342_sg (n : ℕ) : ℕ := n.divisors.sum id

theorem a342_sg_def (n : ℕ) : a342_sg n = ∑ d ∈ n.divisors, d := rfl

theorem a342_sg_mul {a b : ℕ} (h : Nat.Coprime a b) :
    a342_sg (a * b) = a342_sg a * a342_sg b := by
  rw [a342_sg_def, a342_sg_def, a342_sg_def]
  exact Nat.Coprime.sum_divisors_mul h

theorem a342_sg_mul_le (a b : ℕ) : a342_sg (a * b) ≤ a342_sg a * a342_sg b := by
  rw [a342_sg_def, a342_sg_def, a342_sg_def, Nat.divisors_mul, Finset.mul_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_image_le_of_nonneg (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)

theorem a342_mul_sg_le (a b : ℕ) : a * a342_sg b ≤ a342_sg (a * b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.zero_mul]; exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h0 : a342_sg 0 = 0 := rfl
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  rw [a342_sg_def, a342_sg_def]
  have hinj : ∀ x ∈ b.divisors, ∀ y ∈ b.divisors, a * x = a * y → x = y :=
    fun x _ y _ h => Nat.eq_of_mul_eq_mul_left ha h
  have hsub : b.divisors.image (fun d => a * d) ⊆ (a * b).divisors := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_left a hd.1, Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp ha) hd.2⟩
  calc a * ∑ d ∈ b.divisors, d = ∑ d ∈ b.divisors, a * d := Finset.mul_sum _ _ _
    _ = ∑ x ∈ b.divisors.image (fun d => a * d), x :=
        (Finset.sum_image (f := fun x : ℕ => x) hinj).symm
    _ ≤ ∑ x ∈ (a * b).divisors, x := Finset.sum_le_sum_of_subset hsub

theorem a342_sg_one : a342_sg 1 = 1 := by decide

theorem a342_sg_prime {p : ℕ} (hp : p.Prime) : a342_sg p = p + 1 := by
  rw [a342_sg_def, Nat.Prime.sum_divisors hp]

theorem a342_le_sg (n : ℕ) : n ≤ a342_sg n := by
  have h := a342_mul_sg_le n 1
  rw [a342_sg_one, Nat.mul_one] at h
  exact h

theorem a342_succ_le_sg {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ a342_sg n := by
  rw [a342_sg_def]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | rfl
    · exact ⟨Nat.one_dvd _, by omega⟩
    · exact ⟨Nat.dvd_refl _, by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at h
  omega

theorem a342_geom (k : ℕ) : ∑ x ∈ Finset.range (k + 1), 2 ^ x + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, pow_succ 2 (k + 1)]; omega

theorem a342_sg_two_pow (k : ℕ) : a342_sg (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [a342_sg_def, Nat.sum_divisors_prime_pow Nat.prime_two]
  exact a342_geom k

theorem a342_v3 : a342_sg 3 = 4 := by decide +kernel
theorem a342_v8 : a342_sg 8 = 15 := by decide +kernel
theorem a342_v9 : a342_sg 9 = 13 := by decide +kernel
theorem a342_v10 : a342_sg 10 = 18 := by decide +kernel
theorem a342_v48 : a342_sg 48 = 124 := by decide +kernel
theorem a342_v50 : a342_sg 50 = 93 := by decide +kernel
theorem a342_v60 : a342_sg 60 = 168 := by decide +kernel
theorem a342_v100 : a342_sg 100 = 217 := by decide +kernel
theorem a342_s2 : subSums 2 = 4 := by decide +kernel
theorem a342_s8 : subSums 8 = 16 := by decide +kernel

def a342_Smooth (m p : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q < p

def a342_Rough (t p : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ t → p ≤ q

def a342_Prac (n : ℕ) : Prop :=
  ∀ x : ℕ, x ≤ a342_sg n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ s.sum id = x

def a342_H (n : ℕ) : Prop :=
  ∀ m p t : ℕ, n = m * p * t → p.Prime → a342_Smooth m p → a342_Rough t p → p ≤ a342_sg m + 1

theorem a342_cop {m t p : ℕ} (hm : a342_Smooth m p) (ht : a342_Rough t p) : Nat.Coprime m t :=
  Nat.coprime_of_dvd fun q hq h1 h2 => absurd (hm q hq h1) (Nat.not_lt.mpr (ht q hq h2))

theorem a342_smooth_mul {a b p : ℕ} (ha : a342_Smooth a p) (hb : a342_Smooth b p) :
    a342_Smooth (a * b) p := by
  intro q hq h
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact ha q hq h
  · exact hb q hq h

theorem a342_rough_mul {a b p : ℕ} (ha : a342_Rough a p) (hb : a342_Rough b p) :
    a342_Rough (a * b) p := by
  intro q hq h
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact ha q hq h
  · exact hb q hq h

theorem a342_smooth_lt {a p : ℕ} (ha : 0 < a) (h : a < p) : a342_Smooth a p :=
  fun _ _ hd => lt_of_le_of_lt (Nat.le_of_dvd ha hd) h

theorem a342_smooth_pow {a p : ℕ} (ha : a342_Smooth a p) (k : ℕ) : a342_Smooth (a ^ k) p :=
  fun q hq hd => ha q hq (Nat.Prime.dvd_of_dvd_pow hq hd)

theorem a342_rough_dvd {t t' p : ℕ} (ht : a342_Rough t p) (h : t' ∣ t) : a342_Rough t' p :=
  fun q hq hd => ht q hq (Nat.dvd_trans hd h)

theorem a342_rough_minFac (t : ℕ) : a342_Rough t t.minFac :=
  fun _ hq hd => Nat.minFac_le_of_dvd hq.two_le hd

theorem a342_rough_self {p : ℕ} (hp : p.Prime) : a342_Rough p p :=
  fun _ hq hd => le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).1 hd).symm

theorem a342_sg_step {M p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (a : ℕ) :
    a342_sg (M * p ^ (a + 1)) = a342_sg M + p * a342_sg (M * p ^ a) := by
  have hc : ∀ k, Nat.Coprime M (p ^ k) := fun k =>
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM).symm
  rw [a342_sg_mul (hc _), a342_sg_mul (hc _)]
  have h : a342_sg (p ^ (a + 1)) = 1 + p * a342_sg (p ^ a) := by
    rw [a342_sg_def, a342_sg_def, Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
      Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, mul_comm]
  rw [h]; ring

theorem a342_prac_step {M p : ℕ} (hM : a342_Prac M) (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hle : p ≤ a342_sg M + 1) (a : ℕ) : a342_Prac (M * p ^ a) := by
  induction a with
  | zero => rw [pow_zero, Nat.mul_one]; exact hM
  | succ a ih =>
    intro x hx
    rw [a342_sg_step hp hpM a] at hx
    have hM0 : M ≠ 0 := fun h => hpM (h ▸ Nat.dvd_zero p)
    have hp0 : 0 < p := hp.pos
    obtain ⟨y, z, hy, hz, hxyz⟩ : ∃ y z, y ≤ a342_sg (M * p ^ a) ∧ z ≤ a342_sg M ∧
        x = z + p * y := by
      by_cases hc : x / p ≤ a342_sg (M * p ^ a)
      · refine ⟨x / p, x % p, hc, ?_, (Nat.mod_add_div x p).symm⟩
        have := Nat.mod_lt x hp0
        omega
      · have h1 : a342_sg (M * p ^ a) ≤ x / p := by omega
        have h2 : p * a342_sg (M * p ^ a) ≤ x :=
          le_trans (Nat.mul_le_mul_left p h1) (Nat.mul_div_le x p)
        refine ⟨a342_sg (M * p ^ a), x - p * a342_sg (M * p ^ a), le_refl _, ?_, ?_⟩
        · omega
        · omega
    obtain ⟨s1, hs1, hs1x⟩ := hM z hz
    obtain ⟨s2, hs2, hs2x⟩ := ih y hy
    refine ⟨s1 ∪ s2.image (fun d => p * d), ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union, Finset.mem_image] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, Nat.mul_ne_zero hM0 (pow_ne_zero _ hp.ne_zero)⟩
      rcases hd with hd | ⟨d', hd', rfl⟩
      · exact Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hs1 hd)) _
      · have h3 := Nat.dvd_of_mem_divisors (hs2 hd')
        rw [pow_succ, ← mul_assoc, mul_comm p d']
        exact Nat.mul_dvd_mul_right h3 p
    · have hdisj : Disjoint s1 (s2.image (fun d => p * d)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd2
        obtain ⟨d', _, rfl⟩ := hd2
        exact hpM (Nat.dvd_trans (Nat.dvd_mul_right p d') (Nat.dvd_of_mem_divisors (hs1 hd1)))
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h), hs1x, hxyz]
      congr 1
      rw [← hs2x, Finset.mul_sum]
      rfl

theorem a342_prac_one : a342_Prac 1 := by
  intro x hx
  rw [a342_sg_one] at hx
  rcases Nat.eq_zero_or_pos x with rfl | h
  · exact ⟨∅, Finset.empty_subset _, rfl⟩
  · have h1 : x = 1 := by omega
    subst h1
    exact ⟨{1}, by decide, rfl⟩

theorem a342_prac_aux {n : ℕ} (hn : 0 < n) (hH : a342_H n) :
    ∀ r M : ℕ, n = M * r → a342_Prac M → (∀ q : ℕ, q.Prime → q ∣ r → a342_Smooth M q) →
      a342_Prac n := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro M hnM hM hsm
    rcases Nat.lt_or_ge r 2 with hr | hr
    · have hr1 : r = 1 := by
        rcases Nat.eq_zero_or_pos r with h | h
        · rw [h, Nat.mul_zero] at hnM; omega
        · omega
      rw [hnM, hr1, Nat.mul_one]; exact hM
    · have hp : r.minFac.Prime := Nat.minFac_prime (by omega)
      have hpr : r.minFac ∣ r := Nat.minFac_dvd r
      have hmin : a342_Rough r r.minFac := a342_rough_minFac r
      generalize r.minFac = p at hp hpr hmin
      obtain ⟨a, r', hnd, hr'⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : r ≠ 0) p hp.ne_one
      have ha : a ≠ 0 := by
        rintro rfl
        rw [pow_zero, Nat.one_mul] at hr'
        exact hnd (hr' ▸ hpr)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      have hr' : r = p ^ (b + 1) * r' := hr'
      have hr'0 : 0 < r' := by
        rcases Nat.eq_zero_or_pos r' with h | h
        · rw [h, Nat.mul_zero] at hr'; omega
        · exact h
      have hMp : a342_Smooth M p := hsm p hp hpr
      have hpM : ¬ p ∣ M := fun h => Nat.lt_irrefl p (hMp p hp h)
      have hle : p ≤ a342_sg M + 1 := by
        refine hH M p (p ^ b * r') ?_ hp hMp ?_
        · rw [hnM, hr', pow_succ]; ring
        · exact a342_rough_dvd hmin ⟨p, by rw [hr', pow_succ]; ring⟩
      have hlt : r' < r := by
        have h2 : 2 ≤ p ^ (b + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero b) p)
        rw [hr']
        calc r' < 2 * r' := by omega
          _ ≤ p ^ (b + 1) * r' := Nat.mul_le_mul_right r' h2
      apply ih r' hlt (M * p ^ (b + 1)) (by rw [hnM, hr']; ring)
        (a342_prac_step hM hp hpM hle (b + 1))
      intro q hq hqr
      have hqr2 : q ∣ r := hr' ▸ Dvd.dvd.mul_left hqr _
      have hpq : p < q := by
        have h1 : p ≤ q := hmin q hq hqr2
        have h2 : p ≠ q := fun h => hnd (h ▸ hqr)
        omega
      apply a342_smooth_mul (hsm q hq hqr2)
      apply a342_smooth_pow
      intro q' hq' hd
      rw [(Nat.prime_dvd_prime_iff_eq hq' hp).1 hd]; exact hpq

theorem a342_prac_of_H {n : ℕ} (hn : 0 < n) (hH : a342_H n) : a342_Prac n :=
  a342_prac_aux hn hH n 1 (Nat.one_mul n).symm a342_prac_one
    (fun _ hq _ => a342_smooth_lt Nat.one_pos hq.one_lt)

theorem a342_smooth3 {a b c N p : ℕ} (h : a * b * c = N) (ha : 0 < a ∧ a < p)
    (hb : 0 < b ∧ b < p) (hc : 0 < c ∧ c < p) : a342_Smooth N p :=
  h ▸ a342_smooth_mul (a342_smooth_mul (a342_smooth_lt ha.1 ha.2) (a342_smooth_lt hb.1 hb.2))
    (a342_smooth_lt hc.1 hc.2)

theorem a342_repl {n m p t N : ℕ} (hn0 : 0 < n) (hn : n = m * p * t) (hp : p.Prime)
    (hm : a342_Smooth m p) (ht : a342_Rough t p) (hN0 : 0 < N) (hN : N < m * p)
    (hNs : a342_Smooth N p) (hsg : a342_sg m * (p + 1) ≤ a342_sg N) : ¬ han n := by
  intro h
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, Nat.mul_zero] at hn; omega
    · exact h0
  have h1 : a342_sg (N * t) < a342_sg n :=
    h (N * t) (Nat.mul_pos hN0 ht0) (by rw [hn]; exact (Nat.mul_lt_mul_right ht0).mpr hN)
  have e1 : a342_sg (N * t) = a342_sg N * a342_sg t := a342_sg_mul (a342_cop hNs ht)
  have e2 : a342_sg n ≤ a342_sg m * (p + 1) * a342_sg t := by
    rw [hn, mul_assoc, a342_sg_mul (a342_cop hm (a342_rough_mul (a342_rough_self hp) ht)),
      mul_assoc]
    apply Nat.mul_le_mul_left
    have h2 := a342_sg_mul_le p t
    rw [a342_sg_prime hp] at h2
    exact h2
  have e3 : a342_sg m * (p + 1) * a342_sg t ≤ a342_sg N * a342_sg t :=
    Nat.mul_le_mul_right _ hsg
  exact Nat.lt_irrefl _ (lt_of_lt_of_le h1 (le_trans e2 (le_of_le_of_eq e3 e1.symm)))

theorem a342_N1 {k : ℕ} (hk : 2 ≤ k) : 2 * k + 2 ≤ a342_sg (2 * k) := by
  have h := a342_mul_sg_le k 2
  rw [a342_sg_prime Nat.prime_two, mul_comm k 2] at h
  omega

theorem a342_N2 (e u P : ℕ) (hu : Odd u) (hP : Even P) (h4 : 4 * a342_sg (2 ^ e) ≤ P) :
    a342_sg (2 ^ e * u) * (P + 2) ≤ a342_sg (2 ^ e * u * P) := by
  have hs := a342_sg_two_pow e
  have hs1 : 1 ≤ a342_sg (2 ^ e) := le_trans Nat.one_le_two_pow (a342_le_sg _)
  have hP0 : P ≠ 0 := by omega
  obtain ⟨f, v, hv, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hP0
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.one_mul] at hP
    exact (Nat.not_even_iff_odd.mpr hv) hP
  have hF : 2 ≤ 2 ^ f := Nat.le_self_pow hf 2
  have hcu : Nat.Coprime (2 ^ e) u := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hu)
  have hcuv : Nat.Coprime (2 ^ (e + f)) (u * v) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (hu.mul hv))
  have e1 : 2 ^ e * u * (2 ^ f * v) = 2 ^ (e + f) * (u * v) := by rw [pow_add]; ring
  rw [e1, a342_sg_mul hcuv, a342_sg_mul hcu]
  have hS := a342_sg_two_pow (e + f)
  have hSs : a342_sg (2 ^ (e + f)) + 1 = (a342_sg (2 ^ e) + 1) * 2 ^ f := by
    rw [hS, hs, ← pow_add]
    congr 1
    omega
  have huv : v * a342_sg u ≤ a342_sg (u * v) := by
    rw [mul_comm u v]; exact a342_mul_sg_le v u
  clear hs hS hs1 e1 hcu hcuv hP
  generalize a342_sg (2 ^ (e + f)) = S at *
  generalize a342_sg (2 ^ e) = s at *
  generalize 2 ^ f = F at *
  have key : s * (F * v + 2) ≤ S * v := by
    have h5 : 2 * v ≤ F * v := Nat.mul_le_mul_right v hF
    have h6 : S * v + v = s * (F * v) + F * v := by
      calc S * v + v = (S + 1) * v := by ring
        _ = (s + 1) * F * v := by rw [hSs]
        _ = s * (F * v) + F * v := by ring
    have h7 : s * (F * v + 2) = s * (F * v) + 2 * s := by ring
    omega
  calc s * a342_sg u * (F * v + 2) = s * (F * v + 2) * a342_sg u := by ring
    _ ≤ S * v * a342_sg u := Nat.mul_le_mul_right _ key
    _ = S * (v * a342_sg u) := by ring
    _ ≤ S * a342_sg (u * v) := Nat.mul_le_mul_left _ huv

theorem a342_N3 (e k p : ℕ) (hk : p + 1 ≤ 4 * k) :
    a342_sg (2 ^ e) * (p + 1) ≤ a342_sg (3 * 2 ^ e * k) := by
  have h1 := a342_mul_sg_le k (3 * 2 ^ e)
  have hc : Nat.Coprime 3 (2 ^ e) := Nat.Coprime.pow_right e (by decide)
  rw [a342_sg_mul hc, a342_v3, mul_comm k (3 * 2 ^ e)] at h1
  calc a342_sg (2 ^ e) * (p + 1) ≤ a342_sg (2 ^ e) * (4 * k) := Nat.mul_le_mul_left _ hk
    _ = k * (4 * a342_sg (2 ^ e)) := by ring
    _ ≤ _ := h1

theorem a342_B {n m p t : ℕ} (hn0 : 0 < n) (hn : n = m * p * t) (hp : p.Prime)
    (hm : a342_Smooth m p) (ht : a342_Rough t p) (hgt : a342_sg m + 1 < p) (hh : han n) :
    n = 3 ∨ n = 10 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul, Nat.zero_mul] at hn; omega
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, Nat.mul_zero] at hn; omega
    · exact h0
  have hsm1 : 1 ≤ a342_sg m := le_trans (Nat.pos_of_ne_zero hm0) (a342_le_sg m)
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · omega
    · exact h
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  have hPm : P % 2 = 0 := by omega
  have hPe : Even P := Nat.even_iff.mpr hPm
  have hP2 : 2 ≤ P := by omega
  have hPs : a342_Smooth P (P + 1) := a342_smooth_lt (by omega) (Nat.lt_succ_self P)
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  by_cases hu1 : u = 1
  · subst hu1
    rw [Nat.mul_one] at hn hm hgt
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      rw [pow_zero] at hn hm hgt
      rw [a342_sg_one] at hgt
      by_cases hp5 : 5 ≤ P + 1
      · exfalso
        obtain ⟨k, rfl⟩ : ∃ k, P = 2 * k := ⟨P / 2, by omega⟩
        refine a342_repl hn0 hn hp hm ht (by omega) (by omega) hPs ?_ hh
        rw [a342_sg_one]
        have h1 := a342_N1 (k := k) (by omega)
        omega
      · have hP2' : P = 2 := by omega
        subst hP2'
        by_cases h3 : 3 ∣ t
        · exfalso
          obtain ⟨t2, rfl⟩ := h3
          have hr2 : a342_Rough t2 (2 + 1) := a342_rough_dvd ht (Dvd.intro_left 3 rfl)
          have hs8 : a342_Smooth 8 (2 + 1) :=
            a342_smooth3 (a := 2) (b := 2) (c := 2) (by norm_num) (by omega) (by omega) (by omega)
          have h1 : a342_sg (8 * t2) < a342_sg n := hh (8 * t2) (by omega) (by omega)
          rw [a342_sg_mul (a342_cop hs8 hr2), a342_v8] at h1
          have h2 : a342_sg n ≤ a342_sg 9 * a342_sg t2 := by
            rw [hn, show 1 * (2 + 1) * (3 * t2) = 9 * t2 by ring]
            exact a342_sg_mul_le 9 t2
          rw [a342_v9] at h2
          omega
        · by_cases ht1 : t = 1
          · left; rw [hn, ht1]; norm_num
          · exfalso
            have hq : t.minFac.Prime := Nat.minFac_prime ht1
            have hqd : t.minFac ∣ t := Nat.minFac_dvd t
            have hmin := a342_rough_minFac t
            generalize t.minFac = q at hq hqd hmin
            have hq3 : 2 + 1 ≤ q := ht q hq hqd
            have hq3' : q ≠ 3 := fun h => h3 (h ▸ hqd)
            have hq4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by norm_num)
            obtain ⟨t', rfl⟩ := hqd
            obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
            have hQe : Even Q := by
              rcases Nat.Prime.eq_two_or_odd hq with h | h
              · omega
              · exact Nat.even_iff.mpr (by omega)
            have hn' : n = 3 * (Q + 1) * t' := by rw [hn]; ring
            have hN := a342_N2 0 3 Q ⟨1, rfl⟩ hQe (by rw [pow_zero, a342_sg_one]; omega)
            rw [pow_zero, Nat.one_mul] at hN
            have hs3 : a342_Smooth 3 (Q + 1) :=
              a342_smooth3 (a := 3) (b := 1) (c := 1) (by norm_num) (by omega) (by omega)
                (by omega)
            exact a342_repl hn0 hn' hq hs3 (a342_rough_dvd hmin (Dvd.intro_left _ rfl))
              (by omega) (by omega)
              (a342_smooth_mul hs3 (a342_smooth_lt (by omega) (by omega))) hN hh
    · have hs := a342_sg_two_pow e
      have h4 : 4 ≤ 2 ^ (e + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3p : (P + 1) % 3 ≠ 0 := by
        intro h
        have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
        omega
      by_cases hp7 : 7 ≤ P + 1
      · exfalso
        have h6 : P % 6 = 0 ∨ P % 6 = 4 := by omega
        have hk : P + 1 + 1 ≤ 4 * (P / 3) := by
          rcases h6 with h6 | h6 <;> omega
        refine a342_repl hn0 hn hp hm ht (N := 3 * 2 ^ e * (P / 3)) ?_ ?_ ?_
          (a342_N3 e (P / 3) (P + 1) hk) hh
        · exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.two_pow_pos e)) (by omega)
        · calc 3 * 2 ^ e * (P / 3) = 2 ^ e * (3 * (P / 3)) := by ring
            _ < 2 ^ e * (P + 1) := (Nat.mul_lt_mul_left (Nat.two_pow_pos e)).mpr (by omega)
        · exact a342_smooth_mul (a342_smooth_mul (a342_smooth_lt (by norm_num) (by omega))
            (a342_smooth_pow (a342_smooth_lt (by norm_num) (by omega)) e))
            (a342_smooth_lt (by omega) (by omega))
      · have hP4 : P = 4 := by omega
        subst hP4
        have he1 : e = 1 := by
          by_contra hne
          have h8 : 8 ≤ 2 ^ (e + 1) := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        subst he1
        by_cases h5 : 5 ∣ t
        · exfalso
          obtain ⟨t2, rfl⟩ := h5
          have hr2 : a342_Rough t2 (4 + 1) := a342_rough_dvd ht (Dvd.intro_left 5 rfl)
          have hs48 : a342_Smooth 48 (4 + 1) :=
            a342_smooth3 (a := 4) (b := 4) (c := 3) (by norm_num) (by omega) (by omega) (by omega)
          have hn' : n = 50 * t2 := by rw [hn]; ring
          have h1 : a342_sg (48 * t2) < a342_sg n := hh (48 * t2) (by omega) (by omega)
          rw [a342_sg_mul (a342_cop hs48 hr2), a342_v48] at h1
          have h2 : a342_sg n ≤ a342_sg 50 * a342_sg t2 := by
            rw [hn']; exact a342_sg_mul_le 50 t2
          rw [a342_v50] at h2
          omega
        · by_cases ht1 : t = 1
          · right; rw [hn, ht1]; norm_num
          · exfalso
            have hq : t.minFac.Prime := Nat.minFac_prime ht1
            have hqd : t.minFac ∣ t := Nat.minFac_dvd t
            have hmin := a342_rough_minFac t
            generalize t.minFac = q at hq hqd hmin
            have hq5 : 4 + 1 ≤ q := ht q hq hqd
            have hq5' : q ≠ 5 := fun h => h5 (h ▸ hqd)
            have hq6 : q ≠ 6 := fun h => by rw [h] at hq; exact absurd hq (by norm_num)
            obtain ⟨t', rfl⟩ := hqd
            obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
            have hQe : Even Q := by
              rcases Nat.Prime.eq_two_or_odd hq with h | h
              · omega
              · exact Nat.even_iff.mpr (by omega)
            have hQm : Q % 2 = 0 := Nat.even_iff.mp hQe
            have hn' : n = 10 * (Q + 1) * t' := by rw [hn]; ring
            have hs10 : a342_Smooth 10 (Q + 1) :=
              a342_smooth3 (a := 2) (b := 5) (c := 1) (by norm_num) (by omega) (by omega)
                (by omega)
            have hrt : a342_Rough t' (Q + 1) := a342_rough_dvd hmin (Dvd.intro_left _ rfl)
            by_cases hq13 : 13 ≤ Q + 1
            · have h21 : a342_sg (2 ^ 1) = 3 := by
                have h := a342_sg_two_pow 1
                have h' : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
                rw [h'] at h
                omega
              have hN := a342_N2 1 5 Q ⟨2, rfl⟩ hQe (by rw [h21]; omega)
              have e10 : (2 ^ 1 * 5 : ℕ) = 10 := by norm_num
              rw [e10] at hN
              exact a342_repl hn0 hn' hq hs10 hrt (by omega) (by omega)
                (a342_smooth_mul hs10 (a342_smooth_lt (by omega) (by omega))) hN hh
            · have hQ8 : Q ≠ 8 := fun h => by rw [h] at hq; exact absurd hq (by norm_num)
              have hQ : Q = 6 ∨ Q = 10 := by omega
              rcases hQ with rfl | rfl
              · exact a342_repl hn0 hn' hq hs10 hrt (N := 60) (by norm_num) (by norm_num)
                  (a342_smooth3 (a := 4) (b := 3) (c := 5) (by norm_num) (by omega) (by omega)
                    (by omega))
                  (by rw [a342_v10, a342_v60]; norm_num) hh
              · exact a342_repl hn0 hn' hq hs10 hrt (N := 100) (by norm_num) (by norm_num)
                  (a342_smooth3 (a := 4) (b := 5) (c := 5) (by norm_num) (by omega) (by omega)
                    (by omega))
                  (by rw [a342_v10, a342_v100]; norm_num) hh
  · exfalso
    have hu3 : 3 ≤ u := by
      rcases hu with ⟨c, rfl⟩
      omega
    have hsu : 4 ≤ a342_sg u := by
      have h := a342_succ_le_sg (n := u) (by omega)
      omega
    have hc : Nat.Coprime (2 ^ e) u := Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hu)
    have hsm : a342_sg (2 ^ e * u) = a342_sg (2 ^ e) * a342_sg u := a342_sg_mul hc
    have h4 : 4 * a342_sg (2 ^ e) ≤ P := by
      have h : a342_sg (2 ^ e) * 4 ≤ a342_sg (2 ^ e) * a342_sg u := Nat.mul_le_mul_left _ hsu
      omega
    have hN := a342_N2 e u P hu hPe h4
    exact a342_repl hn0 hn hp hm ht (Nat.mul_pos (Nat.pos_of_ne_zero hm0) (by omega))
      ((Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hm0)).mpr (Nat.lt_succ_self P))
      (a342_smooth_mul hm hPs) hN hh

theorem a342_ss_le (n : ℕ) : subSums n ≤ a342_sg n + 1 := by
  unfold subSums
  rw [← Finset.card_range (a342_sg n + 1)]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [Finset.mem_powerset] at hs
  rw [Finset.mem_range]
  have h : s.sum id ≤ n.divisors.sum id := Finset.sum_le_sum_of_subset hs
  exact Nat.lt_succ_of_le h

theorem a342_ss_prac {n : ℕ} (h : a342_Prac n) : subSums n = a342_sg n + 1 := by
  apply le_antisymm (a342_ss_le n)
  unfold subSums
  rw [← Finset.card_range (a342_sg n + 1)]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_range] at hx
  obtain ⟨s, hs, hsx⟩ := h x (by omega)
  rw [Finset.mem_image]
  exact ⟨s, Finset.mem_powerset.mpr hs, hsx⟩

theorem a342_ss_pow (n : ℕ) : subSums n ≤ 2 ^ n.divisors.card := by
  unfold subSums
  exact le_of_le_of_eq Finset.card_image_le (Finset.card_powerset _)

theorem a342_ss_prime {p : ℕ} (hp : p.Prime) : subSums p ≤ 4 := by
  have h := a342_ss_pow p
  have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne, h4] at h
  exact h

theorem a342_s10 : subSums 10 ≤ 16 := by
  have h := a342_ss_pow 10
  have hc : (Nat.divisors 10).card = 4 := by decide +kernel
  have h4 : (2 : ℕ) ^ 4 = 16 := by norm_num
  rw [hc, h4] at h
  exact h

theorem a342_prac_of_han {k : ℕ} (hk : 1 ≤ k) (hh : han k) (h3 : k ≠ 3) (h10 : k ≠ 10) :
    a342_Prac k := by
  apply a342_prac_of_H hk
  intro m p t hn hp hm ht
  by_contra hlt
  have h := a342_B hk hn hp hm ht (by omega) hh
  omega

end OeisA342401Corrected

open OMA.S_oeis_a342401 OeisA342401Corrected OMA.S_oeis_a342401 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342401.main := by
  ext k
  show (1 ≤ k ∧ rec_ k) ↔ (1 ≤ k ∧ han k ∧ k ≠ 3 ∧ k ≠ 10)
  constructor
  · rintro ⟨hk, hr⟩
    have h3 : k ≠ 3 := by
      rintro rfl
      have h1 := hr 2 (by norm_num) (by norm_num)
      have h2 := a342_ss_prime Nat.prime_three
      rw [a342_s2] at h1
      omega
    have h10 : k ≠ 10 := by
      rintro rfl
      have h1 := hr 8 (by norm_num) (by norm_num)
      have h2 := a342_s10
      rw [a342_s8] at h1
      omega
    refine ⟨hk, ?_, h3, h10⟩
    by_contra hnh
    have hnh2 : ∃ m, 1 ≤ m ∧ m < k ∧ a342_sg k ≤ a342_sg m := by
      by_contra hc
      apply hnh
      intro m hm1 hmk
      by_contra hlt
      exact hc ⟨m, hm1, hmk, Nat.le_of_not_lt hlt⟩
    obtain ⟨m, hm1, hmk, hle⟩ := hnh2
    have hex : ∃ j, 1 ≤ j ∧ a342_sg k ≤ a342_sg j := ⟨m, hm1, hle⟩
    have hj := Nat.find_spec hex
    have hjmin : ∀ i, i < Nat.find hex → ¬ (1 ≤ i ∧ a342_sg k ≤ a342_sg i) :=
      fun i hi => Nat.find_min hex hi
    have hjm : Nat.find hex ≤ m := Nat.find_min' hex ⟨hm1, hle⟩
    generalize Nat.find hex = j at hj hjmin hjm
    obtain ⟨hj1, hjle⟩ := hj
    have hjk : j < k := by omega
    have hhj : han j := by
      intro i hi1 hij
      have h := hjmin i hij
      have h' : a342_sg i < a342_sg k := by
        by_contra hc
        exact h ⟨hi1, by omega⟩
      exact lt_of_lt_of_le h' hjle
    have hrj := hr j hj1 hjk
    have hkle := a342_ss_le k
    by_cases hj3 : j = 3
    · subst hj3
      rw [a342_v3] at hjle
      have hk2 := a342_succ_le_sg (n := k) (by omega)
      omega
    by_cases hj10 : j = 10
    · subst hj10
      rw [a342_v10] at hjle
      have hk2 := a342_succ_le_sg (n := k) (by omega)
      have hr2 := hr 2 (by norm_num) (by omega)
      rw [a342_s2] at hr2
      have hk17 : k ≤ 17 := by omega
      clear hex hjmin hhj hrj hkle hk2 hle hmk hjm
      interval_cases k
      · have h := a342_ss_prime (p := 11) (by norm_num); omega
      · exact absurd hjle (by decide +kernel)
      · have h := a342_ss_prime (p := 13) (by norm_num); omega
      · exact absurd hjle (by decide +kernel)
      · exact absurd hjle (by decide +kernel)
      · exact absurd hjle (by decide +kernel)
      · have h := a342_ss_prime (p := 17) (by norm_num); omega
    have hp := a342_prac_of_han hj1 hhj hj3 hj10
    have hsj := a342_ss_prac hp
    omega
  · rintro ⟨hk, hh, h3, h10⟩
    refine ⟨hk, ?_⟩
    have hp := a342_ss_prac (a342_prac_of_han hk hh h3 h10)
    intro m hm hmk
    have h1 : a342_sg m < a342_sg k := hh m hm hmk
    have h2 := a342_ss_le m
    omega
