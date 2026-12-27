import OMAStatements.S_mo_147431

import Mathlib

/-!
# A positive-density set meeting every sequence α βⁿ + r in at most two terms

Write r = c/d and let Q be the set of m > 0 with d m - c nonzero and divisible by no square k², k ≥ 2.
At most two exponents: s_n = d α βⁿ, β = a/b in lowest terms; three exponents n₁ < n₂ < n₃ with s_n ∈ ℤ give
a² ∣ s_{n₃} and b² ∣ s_{n₁}, and β ∉ {0, 1, -1} means |a| ≥ 2 or b ≥ 2 (β = 0 or α = 0 gives s_n = 0, excluded).
Density: the count N(X) of Q up to X lies between A(P, X) - C X / P and A(P, X), where A(P, X) counts the m with
no k² ∣ d m - c for k ≤ P; this condition is periodic, so A(P, X)/X converges, hence N(X)/X is Cauchy; and
N(X) ≥ X/8 - const.
-/

namespace Mo147431Corrected
open OMA.S_mo_147431

def p438_Q (c : ℤ) (d : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ (d : ℤ) * (m : ℤ) - c ≠ 0 ∧
    ∀ k : ℕ, 2 ≤ k → ¬ ((k : ℤ) ^ 2 ∣ (d : ℤ) * (m : ℤ) - c)}

theorem p438_int (a b s1 s2 s3 : ℤ) (e f : ℕ) (hab : IsCoprime a b) (he : 1 ≤ e) (hf : 1 ≤ f)
    (h12 : s2 * b ^ e = s1 * a ^ e) (h23 : s3 * b ^ f = s2 * a ^ f) : a ^ 2 ∣ s3 := by
  have h1 : a ^ e ∣ s2 := by
    have h0 : a ^ e ∣ s2 * b ^ e := ⟨s1, by rw [h12]; ring⟩
    exact (IsCoprime.pow (m := e) (n := e) hab).dvd_of_dvd_mul_right h0
  have h2 : a ∣ s2 := dvd_trans (dvd_pow_self a (by omega)) h1
  obtain ⟨t, ht⟩ := h2
  have h3 : a ^ (f + 1) ∣ s3 * b ^ f := ⟨t, by rw [h23, ht]; ring⟩
  have h4 : a ^ (f + 1) ∣ s3 := (IsCoprime.pow (m := f + 1) (n := f) hab).dvd_of_dvd_mul_right h3
  exact dvd_trans (pow_dvd_pow a (by omega)) h4

theorem p438_s (r α β : ℚ) (n m : ℕ) (h : α * β ^ n + r = (m : ℚ)) :
    ((((r.den : ℤ) * (m : ℤ) - r.num : ℤ)) : ℚ) = (r.den : ℚ) * α * β ^ n := by
  have hr : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
  push_cast
  rw [← h, ← hr]
  ring

theorem p438_step (γ β : ℚ) (s s' : ℤ) (n e : ℕ) (h : (s : ℚ) = γ * β ^ n)
    (h' : (s' : ℚ) = γ * β ^ (n + e)) : s' * (β.den : ℤ) ^ e = s * β.num ^ e := by
  have hq : (s' : ℚ) * (β.den : ℚ) ^ e = (s : ℚ) * (β.num : ℚ) ^ e := by
    rw [h', h, ← Rat.mul_den_eq_num β, mul_pow, pow_add]
    ring
  exact_mod_cast hq

theorem p438_chain (r α β : ℚ) (hβ1 : β ≠ 1) (hβm : β ≠ -1) (n1 n2 n3 m1 m2 m3 : ℕ)
    (h0 : 0 < n1) (h12 : n1 < n2) (h23 : n2 < n3)
    (hm1 : m1 ∈ p438_Q r.num r.den)
    (hm3 : m3 ∈ p438_Q r.num r.den)
    (e1 : α * β ^ n1 + r = (m1 : ℚ)) (e2 : α * β ^ n2 + r = (m2 : ℚ))
    (e3 : α * β ^ n3 + r = (m3 : ℚ)) : False := by
  have q1 := p438_s r α β n1 m1 e1
  have q2 := p438_s r α β n2 m2 e2
  have q3 := p438_s r α β n3 m3 e3
  have hβ0 : β ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by omega), mul_zero] at q1
    exact hm1.2.1 (by exact_mod_cast q1)
  obtain ⟨e, rfl⟩ : ∃ e, n2 = n1 + e := ⟨n2 - n1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, n3 = n1 + e + f := ⟨n3 - (n1 + e), by omega⟩
  have he : 1 ≤ e := by omega
  have hf : 1 ≤ f := by omega
  have E12 := p438_step ((r.den : ℚ) * α) β _ _ n1 e q1 q2
  have E23 := p438_step ((r.den : ℚ) * α) β _ _ (n1 + e) f q2 q3
  have hcop : IsCoprime β.num (β.den : ℤ) := Rat.isCoprime_num_den β
  have hcase : 2 ≤ β.num.natAbs ∨ 2 ≤ β.den := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    have hden : β.den = 1 := by
      have := β.den_pos
      omega
    have hβ : ((β.num : ℤ) : ℚ) = β := Rat.coe_int_num_of_den_eq_one hden
    have hnum : β.num = -1 ∨ β.num = 0 ∨ β.num = 1 := by omega
    rcases hnum with h | h | h
    · rw [h] at hβ
      exact hβm (by rw [← hβ]; norm_num)
    · rw [h] at hβ
      exact hβ0 (by rw [← hβ]; norm_num)
    · rw [h] at hβ
      exact hβ1 (by rw [← hβ]; norm_num)
  rcases hcase with hc | hc
  · have hd := p438_int β.num (β.den : ℤ) _ _ _ e f hcop he hf E12 E23
    rw [← Int.natAbs_pow_two] at hd
    exact hm3.2.2 _ hc hd
  · have hd := p438_int (β.den : ℤ) β.num _ _ _ f e hcop.symm hf he E23.symm E12.symm
    exact hm1.2.2 _ hc hd

theorem p438_encard (T : Set ℕ)
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → False) : T.encard ≤ 2 := by
  by_contra hc
  rw [not_le] at hc
  have h3 : (3 : ℕ∞) ≤ T.encard := by
    have h' := Order.add_one_le_of_lt hc
    rwa [two_add_one_eq_three] at h'
  obtain ⟨t, ht, ht3⟩ := Set.exists_subset_encard_eq h3
  rw [Set.encard_eq_three] at ht3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := ht3
  have hx : x ∈ T := ht (Set.mem_insert _ _)
  have hy : y ∈ T := ht (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hz : z ∈ T := ht (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hxz with b | b <;>
    rcases lt_or_gt_of_ne hyz with c | c
  · exact h x hx y hy z hz a c
  · exact h x hx z hz y hy b c
  · omega
  · exact h z hz x hx y hy b a
  · exact h y hy x hx z hz a b
  · omega
  · exact h y hy z hz x hx c b
  · exact h z hz y hy x hx c a

theorem p438_few (r α β : ℚ) (hβ1 : β ≠ 1) (hβm : β ≠ -1) :
    {n : ℕ | 0 < n ∧ ∃ m ∈ p438_Q r.num r.den, α * β ^ n + r = (m : ℚ)}.encard ≤ 2 := by
  apply p438_encard
  rintro x ⟨hx0, m1, hm1, e1⟩ y ⟨_, m2, _, e2⟩ z ⟨_, m3, hm3, e3⟩ hxy hyz
  exact p438_chain r α β hβ1 hβm x y z m1 m2 m3 hx0 hxy hyz hm1 hm3 e1 e2 e3


def p438_u (c : ℤ) (d : ℕ) (j : ℕ) : ℤ := (d : ℤ) * ((j + 1 : ℕ) : ℤ) - c

def p438_good (c : ℤ) (d : ℕ) (P j : ℕ) : Prop :=
  p438_u c d j ≠ 0 ∧ ∀ k ∈ Finset.Icc 2 P, ¬ ((k : ℤ) ^ 2 ∣ p438_u c d j)

instance p438_good_dec (c : ℤ) (d P : ℕ) : DecidablePred (p438_good c d P) := fun j => by
  unfold p438_good
  infer_instance

def p438_A (c : ℤ) (d P X : ℕ) : Finset ℕ := (Finset.range X).filter (p438_good c d P)

def p438_B (c : ℤ) (d k X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun j => p438_u c d j ≠ 0 ∧ (k : ℤ) ^ 2 ∣ p438_u c d j)

theorem p438_mem_A (c : ℤ) (d P X j : ℕ) :
    j ∈ p438_A c d P X ↔ j < X ∧ p438_good c d P j := by
  unfold p438_A
  rw [Finset.mem_filter, Finset.mem_range]

theorem p438_mem_B (c : ℤ) (d k X j : ℕ) :
    j ∈ p438_B c d k X ↔ j < X ∧ p438_u c d j ≠ 0 ∧ (k : ℤ) ^ 2 ∣ p438_u c d j := by
  unfold p438_B
  rw [Finset.mem_filter, Finset.mem_range]

theorem p438_L1 (c : ℤ) (d P P' X : ℕ) :
    (p438_A c d P X).card ≤
      (p438_A c d P' X).card + ∑ k ∈ Finset.Ioc P P', (p438_B c d k X).card := by
  have hsub : p438_A c d P X ⊆
      p438_A c d P' X ∪ (Finset.Ioc P P').biUnion (fun k => p438_B c d k X) := by
    intro j hj
    rw [p438_mem_A] at hj
    obtain ⟨hjX, hg0⟩ := hj
    have hu : p438_u c d j ≠ 0 := hg0.1
    have hk : ∀ k ∈ Finset.Icc 2 P, ¬ ((k : ℤ) ^ 2 ∣ p438_u c d j) := hg0.2
    by_cases hg : p438_good c d P' j
    · exact Finset.mem_union_left _ ((p438_mem_A c d P' X j).mpr ⟨hjX, hg⟩)
    · apply Finset.mem_union_right
      have hg' : ¬ ∀ k ∈ Finset.Icc 2 P', ¬ ((k : ℤ) ^ 2 ∣ p438_u c d j) :=
        fun hall => hg ⟨hu, hall⟩
      push Not at hg'
      obtain ⟨k, hkI, hkd⟩ := hg'
      rw [Finset.mem_Icc] at hkI
      have hPk : P < k := by
        by_contra hle
        exact hk k (Finset.mem_Icc.mpr ⟨hkI.1, by omega⟩) hkd
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ioc.mpr ⟨hPk, hkI.2⟩,
        (p438_mem_B c d k X j).mpr ⟨hjX, hu, hkd⟩⟩
  calc (p438_A c d P X).card
      ≤ (p438_A c d P' X ∪ (Finset.Ioc P P').biUnion (fun k => p438_B c d k X)).card :=
        Finset.card_le_card hsub
    _ ≤ (p438_A c d P' X).card + ((Finset.Ioc P P').biUnion (fun k => p438_B c d k X)).card :=
        Finset.card_union_le _ _
    _ ≤ (p438_A c d P' X).card + ∑ k ∈ Finset.Ioc P P', (p438_B c d k X).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

theorem p438_L2 (c : ℤ) (d P P' X : ℕ) (h : P ≤ P') :
    (p438_A c d P' X).card ≤ (p438_A c d P X).card := by
  apply Finset.card_le_card
  intro j hj
  rw [p438_mem_A] at hj ⊢
  exact ⟨hj.1, hj.2.1, fun k hk => hj.2.2 k (by
    rw [Finset.mem_Icc] at hk ⊢
    omega)⟩

theorem p438_L4 (c : ℤ) (d k X : ℕ) (hcop : IsCoprime c (d : ℤ)) :
    (p438_B c d k X).card ≤ X / k ^ 2 + 1 := by
  have hmaps : Set.MapsTo (fun j : ℕ => j / k ^ 2) (p438_B c d k X)
      (Finset.range (X / k ^ 2 + 1)) := by
    intro j hj
    have hj' := (p438_mem_B c d k X j).mp (Finset.mem_coe.mp hj)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hj'.1))))
  have hinj : Set.InjOn (fun j : ℕ => j / k ^ 2) (p438_B c d k X : Set ℕ) := by
    intro j hj j' hj' hdiv0
    have hdiv : j / k ^ 2 = j' / k ^ 2 := hdiv0
    have hjB := (p438_mem_B c d k X j).mp (Finset.mem_coe.mp hj)
    have hjB' := (p438_mem_B c d k X j').mp (Finset.mem_coe.mp hj')
    obtain ⟨t, ht⟩ := hjB.2.2
    obtain ⟨t', ht'⟩ := hjB'.2.2
    unfold p438_u at ht ht'
    push_cast at ht ht'
    obtain ⟨x, y, hxy⟩ := hcop
    have hco : IsCoprime ((k : ℤ) ^ 2) (d : ℤ) :=
      ⟨-(x * t), x * ((j : ℤ) + 1) + y, by linear_combination hxy + x * ht⟩
    have hd1 : (k : ℤ) ^ 2 ∣ (d : ℤ) * ((j : ℤ) - (j' : ℤ)) :=
      ⟨t - t', by linear_combination ht - ht'⟩
    have hd2 : (k : ℤ) ^ 2 ∣ (j : ℤ) - (j' : ℤ) := hco.dvd_of_dvd_mul_left hd1
    have hmod : j' % k ^ 2 = j % k ^ 2 := by
      have hm : j' ≡ j [MOD k ^ 2] := Nat.modEq_iff_dvd.mpr (by
        push_cast
        exact hd2)
      exact hm
    calc j = k ^ 2 * (j / k ^ 2) + j % k ^ 2 := (Nat.div_add_mod j (k ^ 2)).symm
      _ = k ^ 2 * (j' / k ^ 2) + j' % k ^ 2 := by rw [hdiv, hmod]
      _ = j' := Nat.div_add_mod j' (k ^ 2)
  calc (p438_B c d k X).card ≤ (Finset.range (X / k ^ 2 + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = X / k ^ 2 + 1 := Finset.card_range _

theorem p438_L5 (c : ℤ) (d k X : ℕ) (hcop : IsCoprime c (d : ℤ)) (hk : 1 ≤ k) (hX : 1 ≤ X) :
    ((p438_B c d k X).card : ℝ) ≤ ((d + c.natAbs + 1 : ℕ) : ℝ) * (X : ℝ) / (k : ℝ) ^ 2 := by
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rcases (p438_B c d k X).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨j, hj⟩ := hne
    rw [p438_mem_B] at hj
    obtain ⟨hjX, hu, hdvd⟩ := hj
    have hle : (k : ℤ) ^ 2 ≤ |p438_u c d j| :=
      Int.le_of_dvd (abs_pos.mpr hu) ((dvd_abs _ _).mpr hdvd)
    have habs : |p438_u c d j| ≤ (d : ℤ) * (X : ℤ) + (c.natAbs : ℤ) := by
      unfold p438_u
      have h1 : (d : ℤ) * ((j + 1 : ℕ) : ℤ) ≤ (d : ℤ) * (X : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hjX) (by positivity)
      have h2 : (0 : ℤ) ≤ (d : ℤ) * ((j + 1 : ℕ) : ℤ) := by positivity
      generalize (d : ℤ) * ((j + 1 : ℕ) : ℤ) = w at h1 h2 ⊢
      generalize (d : ℤ) * (X : ℤ) = w' at h1 ⊢
      rw [abs_le]
      constructor <;> omega
    have hreal : (k : ℝ) ^ 2 ≤ (d : ℝ) * (X : ℝ) + (c.natAbs : ℝ) := by
      exact_mod_cast le_trans hle habs
    have h4 := p438_L4 c d k X hcop
    have h4r : ((p438_B c d k X).card : ℝ) ≤ (X : ℝ) / (k : ℝ) ^ 2 + 1 := by
      have h5 : ((X / k ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((k ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      have h6 : ((p438_B c d k X).card : ℝ) ≤ ((X / k ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at h5 h6
      linarith
    rw [le_div_iff₀ hk2]
    have h7 : ((p438_B c d k X).card : ℝ) * (k : ℝ) ^ 2 ≤ (X : ℝ) + (k : ℝ) ^ 2 := by
      have h8 := mul_le_mul_of_nonneg_right h4r (le_of_lt hk2)
      have h9 : ((X : ℝ) / (k : ℝ) ^ 2 + 1) * (k : ℝ) ^ 2 = (X : ℝ) + (k : ℝ) ^ 2 := by
        field_simp
      linarith
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hc0 : (0 : ℝ) ≤ (c.natAbs : ℝ) := Nat.cast_nonneg _
    have h10 : (c.natAbs : ℝ) ≤ (c.natAbs : ℝ) * (X : ℝ) := le_mul_of_one_le_right hc0 hX1
    push_cast
    linarith

theorem p438_L6 (c : ℤ) (d X : ℕ) (hd : 0 < d) : X ≤ (p438_A c d 1 X).card + 1 := by
  have hsub : Finset.range X ⊆
      p438_A c d 1 X ∪ (Finset.range X).filter (fun j => p438_u c d j = 0) := by
    intro j hj
    by_cases hu : p438_u c d j = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hu⟩)
    · apply Finset.mem_union_left
      rw [p438_mem_A]
      refine ⟨Finset.mem_range.mp hj, hu, ?_⟩
      intro k hk
      rw [Finset.mem_Icc] at hk
      omega
  have hZ : ((Finset.range X).filter (fun j => p438_u c d j = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha0 := (Finset.mem_filter.mp ha).2
    have hb0 := (Finset.mem_filter.mp hb).2
    unfold p438_u at ha0 hb0
    have h : (d : ℤ) * ((a + 1 : ℕ) : ℤ) = (d : ℤ) * ((b + 1 : ℕ) : ℤ) := by linarith
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have h' : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := mul_left_cancel₀ hd0 h
    have h'' : a + 1 = b + 1 := by exact_mod_cast h'
    omega
  calc X = (Finset.range X).card := (Finset.card_range X).symm
    _ ≤ (p438_A c d 1 X ∪ (Finset.range X).filter (fun j => p438_u c d j = 0)).card :=
        Finset.card_le_card hsub
    _ ≤ (p438_A c d 1 X).card + ((Finset.range X).filter (fun j => p438_u c d j = 0)).card :=
        Finset.card_union_le _ _
    _ ≤ (p438_A c d 1 X).card + 1 := Nat.add_le_add_left hZ _

theorem p438_count_congr (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j ↔ q j) (n : ℕ) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => rw [Nat.count_zero, Nat.count_zero]
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    by_cases hp : p n
    · rw [if_pos hp, if_pos ((h n).mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h n).mpr hq))]

theorem p438_count_period (p : ℕ → Prop) [DecidablePred p] (M : ℕ)
    (hp : ∀ j, p (j + M) ↔ p j) (q t : ℕ) :
    Nat.count p (M * q + t) = q * Nat.count p M + Nat.count p t := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | succ q ih =>
    have e : M * (q + 1) + t = M + (M * q + t) := by ring
    rw [e, Nat.count_add,
      p438_count_congr (fun k => p (M + k)) p (fun k => by rw [add_comm]; exact hp k), ih]
    ring

theorem p438_PD (p : ℕ → Prop) [DecidablePred p] (M : ℕ) (hM : 0 < M)
    (hp : ∀ j, p (j + M) ↔ p j) :
    Filter.Tendsto (fun X : ℕ => (Nat.count p X : ℝ) / (X : ℝ)) Filter.atTop
      (nhds ((Nat.count p M : ℝ) / (M : ℝ))) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hbound : ∀ X : ℕ,
      |(Nat.count p X : ℝ) - (Nat.count p M : ℝ) / (M : ℝ) * (X : ℝ)| ≤ (M : ℝ) := by
    intro X
    have h1 := p438_count_period p M hp (X / M) (X % M)
    rw [Nat.div_add_mod] at h1
    have h2 : (X : ℝ) = (M : ℝ) * ((X / M : ℕ) : ℝ) + ((X % M : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod X M).symm
    have h3 : (Nat.count p (X % M) : ℝ) ≤ (M : ℝ) := by
      have h3' : Nat.count p (X % M) ≤ M :=
        le_trans (Nat.count_le p) (le_of_lt (Nat.mod_lt X hM))
      exact_mod_cast h3'
    have h4 : (Nat.count p M : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Nat.count_le p : Nat.count p M ≤ M)
    have h5 : ((X % M : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_of_lt (Nat.mod_lt X hM)
    have h6 : (Nat.count p X : ℝ) =
        ((X / M : ℕ) : ℝ) * (Nat.count p M : ℝ) + (Nat.count p (X % M) : ℝ) := by
      exact_mod_cast h1
    have h0a : (0 : ℝ) ≤ (Nat.count p (X % M) : ℝ) := Nat.cast_nonneg _
    have h0b : (0 : ℝ) ≤ (Nat.count p M : ℝ) := Nat.cast_nonneg _
    have h0c : (0 : ℝ) ≤ ((X % M : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((X / M : ℕ) : ℝ) = a at h2 h6
    generalize ((X % M : ℕ) : ℝ) = b at h2 h5 h0c
    generalize (Nat.count p (X % M) : ℝ) = cnt at h3 h6 h0a
    generalize (Nat.count p M : ℝ) = c0 at h4 h6 h0b ⊢
    have h7 : (Nat.count p X : ℝ) - c0 / (M : ℝ) * (X : ℝ) = cnt - c0 * b / (M : ℝ) := by
      rw [h6, h2]
      field_simp
      ring
    have h8 : c0 * b / (M : ℝ) ≤ (M : ℝ) := by
      rw [div_le_iff₀ hMr]
      exact mul_le_mul h4 h5 h0c (le_of_lt hMr)
    have h9 : (0 : ℝ) ≤ c0 * b / (M : ℝ) := div_nonneg (mul_nonneg h0b h0c) (le_of_lt hMr)
    rw [h7, abs_le]
    constructor <;> linarith
  have hlim0 : Filter.Tendsto (fun X : ℕ => (M : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)
  have hlo : Filter.Tendsto (fun X : ℕ => (Nat.count p M : ℝ) / (M : ℝ) - (M : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((Nat.count p M : ℝ) / (M : ℝ))) := by
    have h := (tendsto_const_nhds (x := (Nat.count p M : ℝ) / (M : ℝ))).sub hlim0
    rwa [sub_zero] at h
  have hup : Filter.Tendsto (fun X : ℕ => (Nat.count p M : ℝ) / (M : ℝ) + (M : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((Nat.count p M : ℝ) / (M : ℝ))) := by
    have h := (tendsto_const_nhds (x := (Nat.count p M : ℝ) / (M : ℝ))).add hlim0
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hb := hbound X
    rw [abs_le] at hb
    have e : ((Nat.count p M : ℝ) / (M : ℝ) - (M : ℝ) / (X : ℝ)) * (X : ℝ)
        = (Nat.count p M : ℝ) / (M : ℝ) * (X : ℝ) - (M : ℝ) := by
      field_simp
    rw [le_div_iff₀ hXr, e]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hb := hbound X
    rw [abs_le] at hb
    have e : ((Nat.count p M : ℝ) / (M : ℝ) + (M : ℝ) / (X : ℝ)) * (X : ℝ)
        = (Nat.count p M : ℝ) / (M : ℝ) * (X : ℝ) + (M : ℝ) := by
      field_simp
    rw [div_le_iff₀ hXr, e]
    linarith

theorem p438_good_iff (c : ℤ) (d P : ℕ) (hP : 2 ≤ P) (j : ℕ) :
    p438_good c d P j ↔ ∀ k ∈ Finset.Icc 2 P, ¬ ((k : ℤ) ^ 2 ∣ p438_u c d j) := by
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨fun hu => ?_, h⟩
    exact h 2 (Finset.mem_Icc.mpr ⟨le_refl 2, hP⟩) (by rw [hu]; exact dvd_zero _)

theorem p438_per (c : ℤ) (d P : ℕ) (hP : 2 ≤ P) (j : ℕ) :
    p438_good c d P (j + P.factorial ^ 2) ↔ p438_good c d P j := by
  have hu : p438_u c d (j + P.factorial ^ 2)
      = p438_u c d j + (d : ℤ) * ((P.factorial ^ 2 : ℕ) : ℤ) := by
    unfold p438_u
    push_cast
    ring
  have hdiv : ∀ k ∈ Finset.Icc 2 P, (k : ℤ) ^ 2 ∣ (d : ℤ) * ((P.factorial ^ 2 : ℕ) : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : k ∣ P.factorial := Nat.dvd_factorial (by omega) hk.2
    have h2 : k ^ 2 ∣ P.factorial ^ 2 := pow_dvd_pow_of_dvd h1 2
    have h3 : ((k ^ 2 : ℕ) : ℤ) ∣ ((P.factorial ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2
    have h4 : ((k ^ 2 : ℕ) : ℤ) = (k : ℤ) ^ 2 := Nat.cast_pow k 2
    rw [h4] at h3
    exact Dvd.dvd.mul_left h3 _
  rw [p438_good_iff c d P hP, p438_good_iff c d P hP, hu]
  constructor
  · intro h k hk hd
    exact h k hk ((dvd_add_left (hdiv k hk)).mpr hd)
  · intro h k hk hd
    exact h k hk ((dvd_add_left (hdiv k hk)).mp hd)

theorem p438_gP (c : ℤ) (d P : ℕ) (hP : 2 ≤ P) :
    ∃ L : ℝ, Filter.Tendsto (fun X : ℕ => ((p438_A c d P X).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds L) := by
  have hM : 0 < P.factorial ^ 2 := by positivity
  refine ⟨(Nat.count (p438_good c d P) (P.factorial ^ 2) : ℝ) / ((P.factorial ^ 2 : ℕ) : ℝ), ?_⟩
  have h := p438_PD (p438_good c d P) (P.factorial ^ 2) hM (p438_per c d P hP)
  have hc : ∀ X : ℕ, (p438_A c d P X).card = Nat.count (p438_good c d P) X := by
    intro X
    rw [Nat.count_eq_card_filter_range]
    rfl
  refine h.congr (fun X => ?_)
  rw [hc X]

theorem p438_abs (c : ℤ) (d X j : ℕ) (hjX : j < X) :
    |p438_u c d j| ≤ (d : ℤ) * (X : ℤ) + (c.natAbs : ℤ) := by
  unfold p438_u
  have h1 : (d : ℤ) * ((j + 1 : ℕ) : ℤ) ≤ (d : ℤ) * (X : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hjX) (by positivity)
  have h2 : (0 : ℤ) ≤ (d : ℤ) * ((j + 1 : ℕ) : ℤ) := by positivity
  generalize (d : ℤ) * ((j + 1 : ℕ) : ℤ) = w at h1 h2 ⊢
  generalize (d : ℤ) * (X : ℤ) = w' at h1 ⊢
  rw [abs_le]
  constructor <;> omega

theorem p438_L3 (c : ℤ) (d X P' : ℕ) (hP : d * X + c.natAbs ≤ P') :
    Set.ncard {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X} = (p438_A c d P' X).card := by
  have hset : {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X}
      = (((p438_A c d P' X).image (fun j => j + 1) : Finset ℕ) : Set ℕ) := by
    ext m
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm0, hu, hk⟩, hmX⟩
      have hum : p438_u c d (m - 1) = (d : ℤ) * (m : ℤ) - c := by
        unfold p438_u
        rw [Nat.sub_add_cancel hm0]
      refine ⟨m - 1, (p438_mem_A c d P' X (m - 1)).mpr ⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [hum]
        exact hu
      · intro k hkI
        rw [hum]
        exact hk k (Finset.mem_Icc.mp hkI).1
    · rintro ⟨j, hj, rfl⟩
      rw [p438_mem_A] at hj
      show (0 < j + 1 ∧ (d : ℤ) * ((j + 1 : ℕ) : ℤ) - c ≠ 0 ∧
        ∀ k : ℕ, 2 ≤ k → ¬ ((k : ℤ) ^ 2 ∣ (d : ℤ) * ((j + 1 : ℕ) : ℤ) - c)) ∧ j + 1 ≤ X
      refine ⟨⟨Nat.succ_pos j, hj.2.1, fun k hk2 hdvd => ?_⟩, by omega⟩
      by_cases hkP : k ≤ P'
      · exact hj.2.2 k (Finset.mem_Icc.mpr ⟨hk2, hkP⟩) hdvd
      · have hle : (k : ℤ) ^ 2 ≤ |p438_u c d j| :=
          Int.le_of_dvd (abs_pos.mpr hj.2.1) ((dvd_abs _ _).mpr hdvd)
        have habs := p438_abs c d X j hj.1
        have h2 : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
        have hkk : (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
        have hP' : (d : ℤ) * (X : ℤ) + (c.natAbs : ℤ) ≤ (P' : ℤ) := by exact_mod_cast hP
        have hlt : (P' : ℤ) < (k : ℤ) := by exact_mod_cast (not_le.mp hkP)
        linarith
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_left_injective 1)]

theorem p438_L4r (c : ℤ) (d k X : ℕ) (hcop : IsCoprime c (d : ℤ)) :
    ((p438_B c d k X).card : ℝ) ≤ (X : ℝ) * ((k : ℝ) ^ 2)⁻¹ + 1 := by
  have h4 := p438_L4 c d k X hcop
  have h5 : ((X / k ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((k ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
  have h6 : ((p438_B c d k X).card : ℝ) ≤ ((X / k ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at h5 h6
  rw [div_eq_mul_inv] at h5
  linarith

theorem p438_S1 (P n : ℕ) (hP : 1 ≤ P) :
    ∑ k ∈ Finset.Ioc P n, ((k : ℝ) ^ 2)⁻¹ ≤ ((P : ℝ))⁻¹ := by
  rcases le_or_gt P n with h | h
  · have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := P) (n := n) (by omega) h
    have h2 : (0 : ℝ) ≤ ((n : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    linarith
  · rw [Finset.Ioc_eq_empty_of_le (le_of_lt h), Finset.sum_empty]
    exact inv_nonneg.mpr (Nat.cast_nonneg P)

theorem p438_S2 (n : ℕ) : ∑ k ∈ Finset.Ioc 1 n, ((k : ℝ) ^ 2)⁻¹ ≤ 3 / 4 := by
  rcases le_or_gt 2 n with h | h
  · rw [← Finset.sum_Ioc_consecutive _ (by omega : 1 ≤ 2) h]
    have h1 := p438_S1 2 n (by omega)
    have h2 : ∑ k ∈ Finset.Ioc (1 : ℕ) 2, ((k : ℝ) ^ 2)⁻¹ = 1 / 4 := by
      have e : Finset.Ioc (1 : ℕ) 2 = {2} := by decide
      rw [e, Finset.sum_singleton]
      norm_num
    rw [h2]
    norm_num at h1
    linarith
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty]
    norm_num

theorem p438_T (c : ℤ) (d P X : ℕ) (hcop : IsCoprime c (d : ℤ)) (hP : 1 ≤ P) (hX : 1 ≤ X) :
    ((p438_A c d P X).card : ℝ) - ((d + c.natAbs + 1 : ℕ) : ℝ) * (X : ℝ) * ((P : ℝ))⁻¹
        ≤ ((Set.ncard {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X} : ℕ) : ℝ) ∧
      ((Set.ncard {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X} : ℕ) : ℝ) ≤ ((p438_A c d P X).card : ℝ) := by
  rw [p438_L3 c d X (d * X + c.natAbs + P) (by omega)]
  constructor
  · have h1 := p438_L1 c d P (d * X + c.natAbs + P) X
    have h1r : ((p438_A c d P X).card : ℝ) ≤ ((p438_A c d (d * X + c.natAbs + P) X).card : ℝ)
        + ∑ k ∈ Finset.Ioc P (d * X + c.natAbs + P), ((p438_B c d k X).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ k ∈ Finset.Ioc P (d * X + c.natAbs + P), ((p438_B c d k X).card : ℝ)
        ≤ ∑ k ∈ Finset.Ioc P (d * X + c.natAbs + P),
          ((d + c.natAbs + 1 : ℕ) : ℝ) * (X : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have h5 := p438_L5 c d k X hcop (by omega) hX
      rw [div_eq_mul_inv] at h5
      exact h5
    rw [← Finset.mul_sum] at h2
    have h3 := p438_S1 P (d * X + c.natAbs + P) hP
    have h4 : (0 : ℝ) ≤ ((d + c.natAbs + 1 : ℕ) : ℝ) * (X : ℝ) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    linarith
  · exact_mod_cast p438_L2 c d P (d * X + c.natAbs + P) X (by omega)

theorem p438_pos (c : ℤ) (d X : ℕ) (hd : 0 < d) (hcop : IsCoprime c (d : ℤ)) (hX : 1 ≤ X) :
    (X : ℝ) / 8 - (8 * ((d + c.natAbs + 1 : ℕ) : ℝ) + 1)
      ≤ ((Set.ncard {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X} : ℕ) : ℝ) := by
  have hT := (p438_T c d (8 * (d + c.natAbs + 1)) X hcop (by omega) hX).1
  have hC : (0 : ℝ) < ((d + c.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have e : ((d + c.natAbs + 1 : ℕ) : ℝ) * (X : ℝ) * (((8 * (d + c.natAbs + 1) : ℕ) : ℝ))⁻¹
      = (X : ℝ) / 8 := by
    rw [Nat.cast_mul]
    field_simp
    norm_num
  rw [e] at hT
  have h1 := p438_L1 c d 1 (8 * (d + c.natAbs + 1)) X
  have h1r : ((p438_A c d 1 X).card : ℝ) ≤ ((p438_A c d (8 * (d + c.natAbs + 1)) X).card : ℝ)
      + ∑ k ∈ Finset.Ioc 1 (8 * (d + c.natAbs + 1)), ((p438_B c d k X).card : ℝ) := by
    exact_mod_cast h1
  have h2 : ∑ k ∈ Finset.Ioc 1 (8 * (d + c.natAbs + 1)), ((p438_B c d k X).card : ℝ)
      ≤ ∑ k ∈ Finset.Ioc 1 (8 * (d + c.natAbs + 1)), ((X : ℝ) * ((k : ℝ) ^ 2)⁻¹ + 1) :=
    Finset.sum_le_sum (fun k _ => p438_L4r c d k X hcop)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, mul_one] at h2
  have h3 := p438_S2 (8 * (d + c.natAbs + 1))
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have h4 := mul_le_mul_of_nonneg_left h3 hX0
  have h5 : ((8 * (d + c.natAbs + 1) - 1 : ℕ) : ℝ) ≤ 8 * ((d + c.natAbs + 1 : ℕ) : ℝ) := by
    have h5' : 8 * (d + c.natAbs + 1) - 1 ≤ 8 * (d + c.natAbs + 1) := Nat.sub_le _ _
    exact_mod_cast h5'
  have h6 : (X : ℝ) ≤ ((p438_A c d 1 X).card : ℝ) + 1 := by
    exact_mod_cast p438_L6 c d X hd
  linarith

theorem p438_density (c : ℤ) (d : ℕ) (hd : 0 < d) (hcop : IsCoprime c (d : ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧ Filter.Tendsto
      (fun X : ℕ => ((Set.ncard {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X} : ℕ) : ℝ) / X)
      Filter.atTop (nhds δ) := by
  have hC : (0 : ℝ) < ((d + c.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hcau : CauchySeq
      (fun X : ℕ => ((Set.ncard {m : ℕ | m ∈ p438_Q c d ∧ m ≤ X} : ℕ) : ℝ) / X) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨P, hPgt⟩ := exists_nat_gt (2 * ((d + c.natAbs + 1 : ℕ) : ℝ) / ε + 2)
    have hq : (0 : ℝ) ≤ 2 * ((d + c.natAbs + 1 : ℕ) : ℝ) / ε := by positivity
    have hP2r : (2 : ℝ) < (P : ℝ) := by linarith
    have hP2 : 2 ≤ P := by
      have : (2 : ℕ) < P := by exact_mod_cast hP2r
      omega
    have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
    have hCP : ((d + c.natAbs + 1 : ℕ) : ℝ) * ((P : ℝ))⁻¹ < ε / 2 := by
      have h1 : 2 * ((d + c.natAbs + 1 : ℕ) : ℝ) / ε < (P : ℝ) := by linarith
      rw [div_lt_iff₀ hε] at h1
      rw [← div_eq_mul_inv, div_lt_iff₀ hPpos]
      linarith
    obtain ⟨L, hL⟩ := p438_gP c d P hP2
    have hg := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hg
    obtain ⟨N1, hN1⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨max N1 1, fun X hX Y hY => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
    have hXY := hN1 X (le_trans (le_max_left _ _) hX) Y (le_trans (le_max_left _ _) hY)
    rw [Real.dist_eq, abs_lt] at hXY ⊢
    have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hYr : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
    obtain ⟨tX1, tX2⟩ := p438_T c d P X hcop (by omega) hX1
    obtain ⟨tY1, tY2⟩ := p438_T c d P Y hcop (by omega) hY1
    have aX1 := div_le_div_of_nonneg_right tX1 (le_of_lt hXr)
    have aX2 := div_le_div_of_nonneg_right tX2 (le_of_lt hXr)
    have aY1 := div_le_div_of_nonneg_right tY1 (le_of_lt hYr)
    have aY2 := div_le_div_of_nonneg_right tY2 (le_of_lt hYr)
    have eX : (((p438_A c d P X).card : ℝ)
        - ((d + c.natAbs + 1 : ℕ) : ℝ) * (X : ℝ) * ((P : ℝ))⁻¹) / (X : ℝ)
        = ((p438_A c d P X).card : ℝ) / (X : ℝ) - ((d + c.natAbs + 1 : ℕ) : ℝ) * ((P : ℝ))⁻¹ := by
      field_simp
    have eY : (((p438_A c d P Y).card : ℝ)
        - ((d + c.natAbs + 1 : ℕ) : ℝ) * (Y : ℝ) * ((P : ℝ))⁻¹) / (Y : ℝ)
        = ((p438_A c d P Y).card : ℝ) / (Y : ℝ) - ((d + c.natAbs + 1 : ℕ) : ℝ) * ((P : ℝ))⁻¹ := by
      field_simp
    rw [eX] at aX1
    rw [eY] at aY1
    constructor <;> linarith
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨δ, ?_, hδ⟩
  have h0 : Filter.Tendsto
      (fun X : ℕ => (8 * ((d + c.natAbs + 1 : ℕ) : ℝ) + 1) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsum := hδ.add h0
  have hge : (1 / 8 : ℝ) ≤ δ + 0 := by
    refine ge_of_tendsto hsum ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hp := p438_pos c d X hd hcop hX
    rw [← add_div, le_div_iff₀ hXr]
    linarith
  linarith

end Mo147431Corrected

open OMA.S_mo_147431 Mo147431Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  constructor
  · intro Q hQ N
    obtain ⟨k0, hk0⟩ := hQ
    refine ⟨(k0 : ℚ), 1, Finset.Icc 1 (N + 1), ?_, ?_⟩
    · rw [Nat.card_Icc]
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨by omega, k0, hk0, by rw [one_pow, mul_one]⟩
  · intro r
    exact ⟨p438_Q r.num r.den, fun m hm => hm.1,
      p438_density r.num r.den r.den_pos (Rat.isCoprime_num_den r),
      fun α β h1 h2 => p438_few r α β h1 h2⟩
