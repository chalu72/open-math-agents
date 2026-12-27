import OMAStatements.S_mo_59432

import Mathlib

/-!
# The growth exponent of the sumset of p-th powers

Upper bound: |A + A| ≤ n². Lower bound for p ≥ 2: if a^p + b^p = c^p + d^p with a ≠ c, then |d - b| divides
a^p - c^p, and since x ↦ (x + t)^p - x^p is strictly increasing, the pair (b, d) is determined by |d - b|. So the
additive energy is at most n² (1 + D) with D the largest number of divisors of an m < n^p, and Cauchy-Schwarz
gives n² ≤ |A + A| (1 + D). An elementary bound d(m)^k ≤ C_k m then gives |A + A| ≥ c_k n^(2 - p/k) for every
k. For p = 1 the sumset has between n and 2n elements. The first conjunct is Cauchy-Davenport for a linear
order and a count of unordered pairs.
-/

namespace Mo59432Corrected
open OMA.S_mo_59432
open scoped Pointwise

-- MODULE 1: divisor bound  d(m)^k <= (k^k)^(2^k) * m
theorem p430_term (k q a : ℕ) (hk : 1 ≤ k) (hq : 2 ≤ q) :
    (a + 1) ^ k ≤ (if q < 2 ^ k then k ^ k else 1) * q ^ a := by
  split_ifs with h
  · have h1 : a + 1 ≤ k * 2 ^ (a / k) := by
      have h2 : a < k * (a / k + 1) := Nat.lt_mul_div_succ a (by omega)
      have h3 : a / k + 1 ≤ 2 ^ (a / k) := Nat.lt_two_pow_self
      calc a + 1 ≤ k * (a / k + 1) := h2
        _ ≤ k * 2 ^ (a / k) := Nat.mul_le_mul_left k h3
    calc (a + 1) ^ k ≤ (k * 2 ^ (a / k)) ^ k := Nat.pow_le_pow_left h1 k
      _ = k ^ k * 2 ^ (k * (a / k)) := by rw [mul_pow, ← pow_mul, mul_comm (a / k) k]
      _ ≤ k ^ k * 2 ^ a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le a k))
      _ ≤ k ^ k * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq a)
  · rw [one_mul]
    have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left h1 k
      _ = (2 ^ k) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ q ^ a := Nat.pow_le_pow_left (by omega) a

theorem p430_div (k m : ℕ) (hk : 1 ≤ k) (hm : m ≠ 0) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m :=
    Nat.prod_factorization_pow_eq_self hm
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  calc ∏ q ∈ m.primeFactors, (m.factorization q + 1) ^ k
      ≤ ∏ q ∈ m.primeFactors, ((if q < 2 ^ k then k ^ k else 1) * q ^ m.factorization q) := by
        apply Finset.prod_le_prod
        · intro i _
          exact Nat.zero_le _
        · intro q hq
          exact p430_term k q _ hk (Nat.prime_of_mem_primeFactors hq).two_le
    _ = (∏ q ∈ m.primeFactors, (if q < 2 ^ k then k ^ k else 1)) * m := by
        rw [Finset.prod_mul_distrib, hprod]
    _ ≤ (k ^ k) ^ (2 ^ k) * m := by
        apply Nat.mul_le_mul_right
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        apply Nat.pow_le_pow_right (Nat.pow_pos (by omega))
        calc (Finset.filter (fun q => q < 2 ^ k) m.primeFactors).card
            ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card (by
              intro q hq
              rw [Finset.mem_filter] at hq
              exact Finset.mem_range.2 hq.2)
          _ = 2 ^ k := Finset.card_range _

-- MODULE 2: the number of (x,y) in [1,n]^2 with y^p - x^p = delta is at most d(|delta|)
theorem p430_gweak (s : ℤ) (hs : 0 < s) (p : ℕ) :
    ∀ x y : ℤ, 0 ≤ x → x ≤ y → (x + s) ^ p - x ^ p ≤ (y + s) ^ p - y ^ p := by
  induction p with
  | zero =>
    intro x y _ _
    simp only [pow_zero, sub_self, le_refl]
  | succ p ih =>
    intro x y hx hxy
    have h1 := ih x y hx hxy
    have h0 : 0 ≤ (x + s) ^ p - x ^ p := sub_nonneg.2 (pow_le_pow_left₀ hx (by linarith) p)
    have h2 : x ^ p ≤ y ^ p := pow_le_pow_left₀ hx hxy p
    have e1 : (x + s) ^ (p + 1) - x ^ (p + 1) = (x + s) * ((x + s) ^ p - x ^ p) + s * x ^ p := by
      ring
    have e2 : (y + s) ^ (p + 1) - y ^ (p + 1) = (y + s) * ((y + s) ^ p - y ^ p) + s * y ^ p := by
      ring
    rw [e1, e2]
    have h3 : (x + s) * ((x + s) ^ p - x ^ p) ≤ (y + s) * ((y + s) ^ p - y ^ p) :=
      mul_le_mul (by linarith) h1 h0 (by linarith)
    have h4 : s * x ^ p ≤ s * y ^ p := mul_le_mul_of_nonneg_left h2 hs.le
    linarith

theorem p430_gstrict (s : ℤ) (hs : 0 < s) (p : ℕ) (hp : 2 ≤ p) (x y : ℤ) (hx : 0 ≤ x)
    (hxy : x < y) : (x + s) ^ p - x ^ p < (y + s) ^ p - y ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 := p430_gweak s hs q x y hx hxy.le
  have h0 : 0 < (x + s) ^ q - x ^ q :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) hx (by omega))
  have h2 : x ^ q ≤ y ^ q := pow_le_pow_left₀ hx hxy.le q
  have e1 : (x + s) ^ (q + 1) - x ^ (q + 1) = (x + s) * ((x + s) ^ q - x ^ q) + s * x ^ q := by
    ring
  have e2 : (y + s) ^ (q + 1) - y ^ (q + 1) = (y + s) * ((y + s) ^ q - y ^ q) + s * y ^ q := by
    ring
  rw [e1, e2]
  have h3 : (x + s) * ((x + s) ^ q - x ^ q) < (y + s) * ((y + s) ^ q - y ^ q) := by
    calc (x + s) * ((x + s) ^ q - x ^ q) < (y + s) * ((x + s) ^ q - x ^ q) :=
          mul_lt_mul_of_pos_right (by linarith) h0
      _ ≤ (y + s) * ((y + s) ^ q - y ^ q) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : s * x ^ q ≤ s * y ^ q := mul_le_mul_of_nonneg_left h2 hs.le
  linarith

theorem p430_Jpos (p : ℕ) (hp : 2 ≤ p) (a b a' b' : ℤ) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hab : a < b) (ht : b - a = b' - a') (he : b ^ p - a ^ p = b' ^ p - a' ^ p) : a = a' := by
  obtain ⟨s, hs⟩ : ∃ s, s = b - a := ⟨_, rfl⟩
  have hb : b = a + s := by linarith
  have hb' : b' = a' + s := by linarith
  have hs0 : 0 < s := by linarith
  rw [hb, hb'] at he
  rcases lt_trichotomy a a' with h | h | h
  · exact absurd he (ne_of_lt (p430_gstrict s hs0 p hp a a' ha h))
  · exact h
  · exact absurd he (ne_of_gt (p430_gstrict s hs0 p hp a' a ha' h))

theorem p430_key (p : ℕ) (hp : 2 ≤ p) (u v u' v' : ℕ) (huv : (u : ℤ) < v)
    (he : (v : ℤ) ^ p - (u : ℤ) ^ p = (v' : ℤ) ^ p - (u' : ℤ) ^ p)
    (hn : ((v : ℤ) - u).natAbs = ((v' : ℤ) - u').natAbs) : u = u' ∧ v = v' := by
  have huv' : (u' : ℤ) < v' := by
    by_contra hc
    have h1 : (v' : ℤ) ^ p ≤ (u' : ℤ) ^ p :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (not_lt.1 hc) p
    have h2 : (u : ℤ) ^ p < (v : ℤ) ^ p := pow_lt_pow_left₀ huv (Nat.cast_nonneg _) (by omega)
    linarith
  have ht : (v : ℤ) - u = (v' : ℤ) - u' := by
    have e : (((v : ℤ) - u).natAbs : ℤ) = ((((v' : ℤ) - u').natAbs : ℕ) : ℤ) := by rw [hn]
    rw [Int.natAbs_of_nonneg (by linarith), Int.natAbs_of_nonneg (by linarith)] at e
    exact e
  have hu := p430_Jpos p hp u v u' v' (Nat.cast_nonneg _) (Nat.cast_nonneg _) huv ht he
  have hv : (v : ℤ) = v' := by linarith
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hv⟩

theorem p430_fibre (p n : ℕ) (hp : 2 ≤ p) (δ : ℤ) (hδ : δ ≠ 0) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun xy : ℕ × ℕ => (xy.2 : ℤ) ^ p - (xy.1 : ℤ) ^ p = δ)).card ≤ δ.natAbs.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun xy : ℕ × ℕ => ((xy.2 : ℤ) - (xy.1 : ℤ)).natAbs)
  · intro xy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hxy
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.2 hδ⟩
    rw [Int.natAbs_dvd_natAbs, ← hxy.2]
    exact sub_dvd_pow_sub_pow _ _ p
  · intro xy hxy xy' hxy' hab
    rw [Finset.mem_coe, Finset.mem_filter] at hxy hxy'
    obtain ⟨x, y⟩ := xy
    obtain ⟨x', y'⟩ := xy'
    have h1 : (y : ℤ) ^ p - (x : ℤ) ^ p = δ := hxy.2
    have h2 : (y' : ℤ) ^ p - (x' : ℤ) ^ p = δ := hxy'.2
    have hab2 : ((y : ℤ) - x).natAbs = ((y' : ℤ) - x').natAbs := hab
    rcases lt_trichotomy (x : ℤ) (y : ℤ) with h | h | h
    · obtain ⟨e1, e2⟩ := p430_key p hp x y x' y' h (h1.trans h2.symm) hab2
      rw [e1, e2]
    · exfalso
      rw [h, sub_self] at h1
      exact hδ h1.symm
    · have hab' : ((x : ℤ) - y).natAbs = ((x' : ℤ) - y').natAbs := by
        rw [← Int.natAbs_neg, neg_sub, hab2, ← Int.natAbs_neg, neg_sub]
      obtain ⟨e1, e2⟩ := p430_key p hp y x y' x' h (by linarith) hab'
      rw [e1, e2]

-- MODULE 3: energy bound and the lower bound for the sumset in natural numbers
theorem p430_mem (p n : ℕ) (a : ℤ) :
    a ∈ Ap p n ↔ ∃ k : ℕ, k ∈ Finset.Icc 1 n ∧ (k : ℤ) ^ p = a := by
  unfold Ap
  exact Finset.mem_image

theorem p430_card (p n : ℕ) (hp : 1 ≤ p) : (Ap p n).card = n := by
  unfold Ap
  rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro x _ y _ h
  have h1 : (x : ℤ) ^ p = (y : ℤ) ^ p := h
  have h2 : x ^ p = y ^ p := by exact_mod_cast h1
  exact Nat.pow_left_injective (by omega) h2

theorem p430_bounds (p n : ℕ) (a : ℤ) (ha : a ∈ Ap p n) : 1 ≤ a ∧ a ≤ (n : ℤ) ^ p := by
  rw [p430_mem] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  rw [Finset.mem_Icc] at hk
  have h1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk.1
  have h2 : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk.2
  exact ⟨one_le_pow₀ h1, pow_le_pow_left₀ (by linarith) h2 p⟩

theorem p430_diag (s : Finset ℤ) :
    (Finset.filter (fun b : ℤ × ℤ => b.1 = b.2) (s ×ˢ s)).card ≤ s.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hb
    exact Finset.mem_coe.2 hb.1.1
  · intro b hb b' hb' h
    rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
    exact Prod.ext h (by rw [← hb.2, ← hb'.2]; exact h)

theorem p430_Ga (p n D : ℕ) (hp : 2 ≤ p)
    (hD : ∀ m : ℕ, m ≠ 0 → m < n ^ p → m.divisors.card ≤ D)
    (a1 a2 : ℤ) (h1 : a1 ∈ Ap p n) (h2 : a2 ∈ Ap p n) (hne : a1 ≠ a2) :
    (Finset.filter (fun b : ℤ × ℤ => a1 + b.1 = a2 + b.2) (Ap p n ×ˢ Ap p n)).card ≤ D := by
  have hδ : a1 - a2 ≠ 0 := sub_ne_zero.2 hne
  have hsub : Finset.filter (fun b : ℤ × ℤ => a1 + b.1 = a2 + b.2) (Ap p n ×ˢ Ap p n) ⊆
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun xy : ℕ × ℕ => (xy.2 : ℤ) ^ p - (xy.1 : ℤ) ^ p = a1 - a2)).image
          (fun xy : ℕ × ℕ => ((xy.1 : ℤ) ^ p, (xy.2 : ℤ) ^ p)) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_product, p430_mem, p430_mem] at hb
    obtain ⟨⟨⟨x, hx, hx2⟩, ⟨y, hy, hy2⟩⟩, hb3⟩ := hb
    rw [Finset.mem_image]
    refine ⟨(x, y), ?_, Prod.ext hx2 hy2⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx, hy⟩, ?_⟩
    show (y : ℤ) ^ p - (x : ℤ) ^ p = a1 - a2
    rw [hx2, hy2]
    linarith
  have hb1 := p430_bounds p n a1 h1
  have hb2 := p430_bounds p n a2 h2
  have hlt : (a1 - a2).natAbs < n ^ p := by
    have h3 : (((a1 - a2).natAbs : ℕ) : ℤ) < ((n ^ p : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_lt, Nat.cast_pow]
      constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
    exact_mod_cast h3
  calc (Finset.filter (fun b : ℤ × ℤ => a1 + b.1 = a2 + b.2) (Ap p n ×ˢ Ap p n)).card
      ≤ (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun xy : ℕ × ℕ => (xy.2 : ℤ) ^ p - (xy.1 : ℤ) ^ p = a1 - a2)).image
          (fun xy : ℕ × ℕ => ((xy.1 : ℤ) ^ p, (xy.2 : ℤ) ^ p))).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun xy : ℕ × ℕ => (xy.2 : ℤ) ^ p - (xy.1 : ℤ) ^ p = a1 - a2)).card :=
        Finset.card_image_le
    _ ≤ (a1 - a2).natAbs.divisors.card := p430_fibre p n hp _ hδ
    _ ≤ D := hD _ (Int.natAbs_ne_zero.2 hδ) hlt

theorem p430_energy (p n D : ℕ) (hp : 2 ≤ p)
    (hD : ∀ m : ℕ, m ≠ 0 → m < n ^ p → m.divisors.card ≤ D) :
    Finset.addEnergy (Ap p n) (Ap p n) ≤ n * n + n * n * D := by
  have hc : (Ap p n).card = n := p430_card p n (by omega)
  unfold Finset.addEnergy
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Ap p n ×ˢ Ap p n) (by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    exact Finset.mem_coe.2 hx.1.1)]
  have hterm : ∀ a ∈ Ap p n ×ˢ Ap p n,
      (Finset.filter (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1 = a)
        (Finset.filter (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1.1 + x.2.1 = x.1.2 + x.2.2)
          ((Ap p n ×ˢ Ap p n) ×ˢ Ap p n ×ˢ Ap p n))).card ≤
        (if a.1 = a.2 then n else 0) + D := by
    intro a ha
    rw [Finset.mem_product] at ha
    have hG : (Finset.filter (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1 = a)
        (Finset.filter (fun x : (ℤ × ℤ) × ℤ × ℤ => x.1.1 + x.2.1 = x.1.2 + x.2.2)
          ((Ap p n ×ˢ Ap p n) ×ˢ Ap p n ×ˢ Ap p n))).card ≤
        (Finset.filter (fun b : ℤ × ℤ => a.1 + b.1 = a.2 + b.2) (Ap p n ×ˢ Ap p n)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hx
        rw [Finset.mem_coe, Finset.mem_filter]
        obtain ⟨⟨⟨_, hx2⟩, hx3⟩, hx4⟩ := hx
        refine ⟨hx2, ?_⟩
        rw [← hx4]
        exact hx3
      · intro x hx x' hx' h
        rw [Finset.mem_coe, Finset.mem_filter] at hx hx'
        exact Prod.ext (hx.2.trans hx'.2.symm) h
    by_cases hd : a.1 = a.2
    · rw [if_pos hd]
      have h5 : (Finset.filter (fun b : ℤ × ℤ => a.1 + b.1 = a.2 + b.2)
          (Ap p n ×ˢ Ap p n)).card ≤ n := by
        calc (Finset.filter (fun b : ℤ × ℤ => a.1 + b.1 = a.2 + b.2) (Ap p n ×ˢ Ap p n)).card
            ≤ (Finset.filter (fun b : ℤ × ℤ => b.1 = b.2) (Ap p n ×ˢ Ap p n)).card :=
              Finset.card_le_card (by
                intro b hb
                rw [Finset.mem_filter] at hb ⊢
                refine ⟨hb.1, ?_⟩
                have h6 := hb.2
                rw [hd] at h6
                exact add_left_cancel h6)
          _ ≤ (Ap p n).card := p430_diag _
          _ = n := hc
      omega
    · rw [if_neg hd]
      have h5 := p430_Ga p n D hp hD a.1 a.2 ha.1 ha.2 hd
      omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, Finset.card_product, hc]
  have h7 := p430_diag (Ap p n)
  rw [hc] at h7
  exact Nat.add_le_add_right (Nat.mul_le_mul_right n h7) _

theorem p430_lower (p n k : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n ^ (2 * k) ≤ (Ap p n + Ap p n).card ^ k * (2 ^ k * ((k ^ k) ^ (2 ^ k) * n ^ p)) := by
  have hnp : 0 < n ^ p := Nat.pow_pos (by omega)
  have hC : 0 < (k ^ k) ^ (2 ^ k) := Nat.pow_pos (Nat.pow_pos (by omega))
  obtain ⟨D, hD, hDk⟩ : ∃ D : ℕ, (∀ m : ℕ, m ≠ 0 → m < n ^ p → m.divisors.card ≤ D) ∧
      D ^ k ≤ (k ^ k) ^ (2 ^ k) * n ^ p := by
    refine ⟨(Finset.range (n ^ p)).sup (fun m => m.divisors.card), ?_, ?_⟩
    · intro m _ hm
      exact Finset.le_sup (f := fun m => m.divisors.card) (Finset.mem_range.2 hm)
    · obtain ⟨m0, hm0, hm1⟩ := Finset.exists_mem_eq_sup (Finset.range (n ^ p))
        ⟨0, Finset.mem_range.2 hnp⟩ (fun m => m.divisors.card)
      rw [hm1]
      by_cases h0 : m0 = 0
      · subst h0
        rw [Nat.divisors_zero, Finset.card_empty, zero_pow (by omega)]
        exact Nat.zero_le _
      · exact (p430_div k m0 hk h0).trans (Nat.mul_le_mul_left _ (Finset.mem_range.1 hm0).le)
  have hE := p430_energy p n D hp hD
  have hCS := Finset.le_card_add_mul_addEnergy (Ap p n) (Ap p n)
  rw [p430_card p n (by omega)] at hCS
  have h1 : n ^ 2 * n ^ 2 ≤ (Ap p n + Ap p n).card * (n * n + n * n * D) :=
    hCS.trans (Nat.mul_le_mul_left _ hE)
  have h2 : n ^ 2 ≤ (Ap p n + Ap p n).card * (1 + D) := by
    have h3 : n ^ 2 * n ^ 2 ≤ n ^ 2 * ((Ap p n + Ap p n).card * (1 + D)) := by
      calc n ^ 2 * n ^ 2 ≤ (Ap p n + Ap p n).card * (n * n + n * n * D) := h1
        _ = n ^ 2 * ((Ap p n + Ap p n).card * (1 + D)) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))
  have h4 : (1 + D) ^ k ≤ 2 ^ k * ((k ^ k) ^ (2 ^ k) * n ^ p) := by
    by_cases hD0 : D = 0
    · rw [hD0, add_zero, one_pow]
      exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.mul_pos hC hnp)
    · calc (1 + D) ^ k ≤ (2 * D) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * D ^ k := mul_pow 2 D k
        _ ≤ 2 ^ k * ((k ^ k) ^ (2 ^ k) * n ^ p) := Nat.mul_le_mul_left _ hDk
  calc n ^ (2 * k) = (n ^ 2) ^ k := pow_mul n 2 k
    _ ≤ ((Ap p n + Ap p n).card * (1 + D)) ^ k := Nat.pow_le_pow_left h2 k
    _ = (Ap p n + Ap p n).card ^ k * (1 + D) ^ k := mul_pow _ _ _
    _ ≤ (Ap p n + Ap p n).card ^ k * (2 ^ k * ((k ^ k) ^ (2 ^ k) * n ^ p)) :=
        Nat.mul_le_mul_left _ h4

-- MODULE 4: from logarithmic bounds to the limit
theorem p430_lim (c K1 : ℝ) (f : ℕ → ℕ)
    (hup : ∀ n : ℕ, 2 ≤ n → Real.log (f n) ≤ c * Real.log n + K1)
    (hlo : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      (c - ε) * Real.log n - K ≤ Real.log (f n)) :
    Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) Filter.atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K2, hK2⟩ := hlo (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * (|K1| + |K2|) / ε))
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left N 2) hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hL : 2 * (|K1| + |K2|) / ε < Real.log n :=
    (Real.lt_log_iff_exp_lt hnpos).2 (lt_of_lt_of_le hN hnN)
  have ha1 := abs_nonneg K1
  have ha2 := abs_nonneg K2
  have hk1 := le_abs_self K1
  have hk2 := le_abs_self K2
  have hL0 : 0 < Real.log n := lt_of_le_of_lt (by positivity) hL
  have hL2 : 2 * (|K1| + |K2|) < ε * Real.log n := by
    rw [div_lt_iff₀ hε] at hL
    linarith
  have h1 := hup n hn2
  have h2 := hK2 n hn2
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hL0]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hL0]
    nlinarith

-- MODULE 5: the three conjuncts
theorem p430_ge2 (p : ℕ) (hp : 2 ≤ p) :
    Filter.Tendsto (fun n : ℕ => Real.log ((Ap p n + Ap p n).card) / Real.log n)
      Filter.atTop (nhds 2) := by
  apply p430_lim 2 0 (fun n => (Ap p n + Ap p n).card)
  · intro n hn
    have hcard := p430_card p n (by omega)
    have hne : (Ap p n).Nonempty := Finset.card_pos.1 (by omega)
    have h1 : (Ap p n + Ap p n).card ≤ n ^ 2 := by
      have h0 := Finset.card_add_le (s := Ap p n) (t := Ap p n)
      rw [hcard] at h0
      rw [sq]
      exact h0
    have hpos : 0 < (Ap p n + Ap p n).card := Finset.card_pos.2 (Finset.Nonempty.add hne hne)
    have h2 : (((Ap p n + Ap p n).card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by exact_mod_cast hpos) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  · intro ε hε
    obtain ⟨k0, hk0⟩ := exists_nat_gt ((p : ℝ) / ε)
    obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ((k0 + 1) ^ (k0 + 1)) ^ (2 ^ (k0 + 1)) := ⟨_, rfl⟩
    have hCpos : 0 < C := by
      rw [hC]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    refine ⟨Real.log 2 + Real.log (C : ℝ), fun n hn => ?_⟩
    have hcard := p430_card p n (by omega)
    have hne : (Ap p n).Nonempty := Finset.card_pos.1 (by omega)
    have hpos : 0 < (Ap p n + Ap p n).card := Finset.card_pos.2 (Finset.Nonempty.add hne hne)
    have hlow := p430_lower p n (k0 + 1) hp (by omega) (by omega)
    rw [← hC] at hlow
    have hSr : (0 : ℝ) < (((Ap p n + Ap p n).card : ℕ) : ℝ) := by exact_mod_cast hpos
    have hnr : (0 : ℝ) < (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCpos
    have hR : (n : ℝ) ^ (2 * (k0 + 1)) ≤
        (((Ap p n + Ap p n).card : ℕ) : ℝ) ^ (k0 + 1) *
          ((2 : ℝ) ^ (k0 + 1) * ((C : ℝ) * (n : ℝ) ^ p)) := by exact_mod_cast hlow
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    push_cast at hlog
    have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have hC0 : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg hCr
    have hkp : (p : ℝ) < ε * ((k0 : ℝ) + 1) := by
      rw [div_lt_iff₀ hε] at hk0
      nlinarith
    have hk1 : (0 : ℝ) < (k0 : ℝ) + 1 := by positivity
    have hmain : ((k0 : ℝ) + 1) * ((2 - ε) * Real.log (n : ℝ) - (Real.log 2 + Real.log (C : ℝ))) ≤
        ((k0 : ℝ) + 1) * Real.log (((Ap p n + Ap p n).card : ℕ) : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hkp.le) hL0, mul_nonneg (Nat.cast_nonneg k0 : (0 : ℝ) ≤ k0) hC0]
    exact le_of_mul_le_mul_left hmain hk1

theorem p430_one :
    Filter.Tendsto (fun n : ℕ => Real.log ((Ap 1 n + Ap 1 n).card) / Real.log n)
      Filter.atTop (nhds 1) := by
  apply p430_lim 1 (Real.log 2) (fun n => (Ap 1 n + Ap 1 n).card)
  · intro n hn
    have hcard := p430_card 1 n (le_refl 1)
    have hne : (Ap 1 n).Nonempty := Finset.card_pos.1 (by omega)
    have hpos : 0 < (Ap 1 n + Ap 1 n).card := Finset.card_pos.2 (Finset.Nonempty.add hne hne)
    have hsub : Ap 1 n + Ap 1 n ⊆ Finset.Icc (2 : ℤ) (2 * (n : ℤ)) := by
      rw [Finset.add_subset_iff]
      intro x hx y hy
      have bx := p430_bounds 1 n x hx
      have bz := p430_bounds 1 n y hy
      rw [pow_one] at bx bz
      rw [Finset.mem_Icc]
      constructor <;> linarith [bx.1, bx.2, bz.1, bz.2]
    have h1 : (Ap 1 n + Ap 1 n).card ≤ 2 * n := by
      calc (Ap 1 n + Ap 1 n).card ≤ (Finset.Icc (2 : ℤ) (2 * (n : ℤ))).card :=
            Finset.card_le_card hsub
        _ = (2 * (n : ℤ) + 1 - 2).toNat := Int.card_Icc _ _
        _ ≤ 2 * n := by omega
    have h2 : (((Ap 1 n + Ap 1 n).card : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    have hnr : (0 : ℝ) < (n : ℝ) := by
      have h4 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h3 := Real.log_le_log (by exact_mod_cast hpos) h2
    rw [Real.log_mul (by norm_num) hnr.ne'] at h3
    linarith
  · intro ε hε
    refine ⟨0, fun n hn => ?_⟩
    have hcard := p430_card 1 n (le_refl 1)
    have hne : (Ap 1 n).Nonempty := Finset.card_pos.1 (by omega)
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hne
    rw [hcard] at hcd
    have h1 : n ≤ (Ap 1 n + Ap 1 n).card := by omega
    have h2 : (n : ℝ) ≤ (((Ap 1 n + Ap 1 n).card : ℕ) : ℝ) := by exact_mod_cast h1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := Real.log_le_log (by linarith) h2
    have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg hε.le hL0]

theorem p430_old (A : Finset ℤ) (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  constructor
  · have h := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
    omega
  · have hsub : A + A ⊆
        A.sym2.image (Sym2.lift ⟨fun a b : ℤ => a + b, fun a b => add_comm a b⟩) := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [Finset.mem_image]
      exact ⟨s(a, b), Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩, rfl⟩
    have h1 : (A + A).card ≤ (A.card + 1).choose 2 := by
      calc (A + A).card
          ≤ (A.sym2.image (Sym2.lift ⟨fun a b : ℤ => a + b, fun a b => add_comm a b⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ A.sym2.card := Finset.card_image_le
        _ = (A.card + 1).choose 2 := Finset.card_sym2 A
    rw [Nat.choose_two_right, Nat.add_sub_cancel] at h1
    have h2 := Nat.mul_div_le ((A.card + 1) * A.card) 2
    calc 2 * (A + A).card ≤ 2 * ((A.card + 1) * A.card / 2) := Nat.mul_le_mul_left 2 h1
      _ ≤ (A.card + 1) * A.card := h2
      _ = A.card * (A.card + 1) := Nat.mul_comm _ _

end Mo59432Corrected

open scoped Pointwise in
open OMA.S_mo_59432 Mo59432Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  exact ⟨p430_old, p430_one, p430_ge2⟩
