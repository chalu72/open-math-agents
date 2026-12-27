import OMAStatements.S_mo_396107

import Mathlib

/-!
# The Gaussian coefficient identity for all q, v, m, s, r

Everything is built from the q-Pascal recursion of `qbN`. Write G n k for `qbN q n k` as an integer and
μ(l) = (-1)^l q^(l(l-1)/2).

* Factorial form G(k+j, k) [k]! [j]! = [k+j]!, hence symmetry and G(k+j, k+i) G(k+i, k) = G(k+j, k) G(j, i).
* q-Vandermonde: G(A+B, K) = Σ_k G(A, K-k) G(B, k) q^(k (A - (K-k))), and its reflected form.
* Alternating sum: Σ_l μ(l) G(n+1, l) = 0.
* With a = v-r-s and b = v-m expand G(a+i, b) by Vandermonde and exchange the sums: the sum over i collapses
  to G(j, k) G(m-k, s-k) for k ≤ s, the sum over j to the single term k = r, which is the right-hand side.
-/

namespace Mo396107Corrected
open OMA.S_mo_396107

/-- The Gaussian coefficient of the statement, as an integer. -/
def p413_G (q n k : ℕ) : ℤ := (qbN q n k : ℤ)

/-- The Moebius weight `(-1)^l q^(l(l-1)/2)`. -/
def p413_mu (q l : ℕ) : ℤ := (-1) ^ l * (q : ℤ) ^ (l * (l - 1) / 2)

/-- The `q`-number `1 + q + ... + q^(n-1)`. -/
def p413_qn (q n : ℕ) : ℤ := ∑ t ∈ Finset.range n, (q : ℤ) ^ t

/-- The `q`-factorial. -/
def p413_qf (q n : ℕ) : ℤ := ∏ i ∈ Finset.range n, p413_qn q (i + 1)

theorem p413_qbN_succ (q n k : ℕ) :
    qbN q (n + 1) (k + 1) = qbN q n k + q ^ (k + 1) * qbN q n (k + 1) := by
  rw [qbN]

theorem p413_qbN_zero (q : ℕ) : ∀ n k : ℕ, n < k → qbN q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k h
    cases k with
    | zero => omega
    | succ k => rw [qbN]
  | succ n ih =>
    intro k h
    cases k with
    | zero => omega
    | succ k =>
      rw [p413_qbN_succ, ih k (by omega), ih (k + 1) (by omega), Nat.mul_zero]

theorem p413_G_zero (q : ℕ) {n k : ℕ} (h : n < k) : p413_G q n k = 0 := by
  unfold p413_G
  rw [p413_qbN_zero q n k h, Nat.cast_zero]

theorem p413_G_right (q n : ℕ) : p413_G q n 0 = 1 := by
  unfold p413_G
  cases n with
  | zero => rw [qbN, Nat.cast_one]
  | succ n => rw [qbN, Nat.cast_one]

theorem p413_G_pascal (q n k : ℕ) :
    p413_G q (n + 1) (k + 1) = p413_G q n k + (q : ℤ) ^ (k + 1) * p413_G q n (k + 1) := by
  unfold p413_G
  rw [p413_qbN_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

theorem p413_G_self (q : ℕ) : ∀ n : ℕ, p413_G q n n = 1 := by
  intro n
  induction n with
  | zero => exact p413_G_right q 0
  | succ n ih => rw [p413_G_pascal, ih, p413_G_zero q (Nat.lt_succ_self n), mul_zero, add_zero]

theorem p413_qn_pos (q i : ℕ) : 0 < p413_qn q (i + 1) := by
  unfold p413_qn
  rw [Finset.sum_range_succ', pow_zero]
  have h : 0 ≤ ∑ t ∈ Finset.range i, (q : ℤ) ^ (t + 1) :=
    Finset.sum_nonneg (fun t _ => by positivity)
  linarith

theorem p413_qf_ne (q n : ℕ) : p413_qf q n ≠ 0 :=
  ne_of_gt (Finset.prod_pos (fun i _ => p413_qn_pos q i))

theorem p413_qf_zero (q : ℕ) : p413_qf q 0 = 1 := Finset.prod_range_zero _

theorem p413_qf_succ (q n : ℕ) : p413_qf q (n + 1) = p413_qf q n * p413_qn q (n + 1) :=
  Finset.prod_range_succ _ _

theorem p413_qn_add (q k j : ℕ) :
    p413_qn q (k + j) = p413_qn q k + (q : ℤ) ^ k * p413_qn q j := by
  unfold p413_qn
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [pow_add]

/-- The factorial form of the Gaussian coefficient. -/
theorem p413_fact (q : ℕ) : ∀ k j : ℕ,
    p413_G q (k + j) k * p413_qf q k * p413_qf q j = p413_qf q (k + j) := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [Nat.zero_add, p413_G_right, p413_qf_zero]
    ring
  | succ k ihk =>
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, p413_G_self, p413_qf_zero]
      ring
    | succ j ihj =>
      have h1 := ihk (j + 1)
      have h2 := ihj
      rw [show k + (j + 1) = k + 1 + j by omega, p413_qf_succ q j] at h1
      rw [p413_qf_succ q k] at h2
      have h3 := p413_qn_add q (k + 1) (j + 1)
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 from rfl] at h3
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 from rfl, p413_G_pascal,
        p413_qf_succ q (k + 1 + j), p413_qf_succ q k, p413_qf_succ q j]
      linear_combination p413_qn q (k + 1) * h1
        + ((q : ℤ) ^ (k + 1) * p413_qn q (j + 1)) * h2 - p413_qf q (k + 1 + j) * h3

theorem p413_G_symm (q k j : ℕ) : p413_G q (k + j) k = p413_G q (k + j) j := by
  have h1 := p413_fact q k j
  have h2 := p413_fact q j k
  rw [Nat.add_comm j k] at h2
  have h : p413_G q (k + j) k * (p413_qf q k * p413_qf q j) =
      p413_G q (k + j) j * (p413_qf q k * p413_qf q j) := by
    linear_combination h1 - h2
  exact mul_right_cancel₀ (mul_ne_zero (p413_qf_ne q k) (p413_qf_ne q j)) h

theorem p413_G_symm' (q : ℕ) {n k : ℕ} (h : k ≤ n) : p413_G q n (n - k) = p413_G q n k := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm k u]
  exact p413_G_symm q u k

theorem p413_tri (q k j i : ℕ) :
    p413_G q (k + j) (k + i) * p413_G q (k + i) k = p413_G q (k + j) k * p413_G q j i := by
  by_cases h : i ≤ j
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have f1 := p413_fact q (k + i) t
    have f2 := p413_fact q k i
    have f3 := p413_fact q k (i + t)
    have f4 := p413_fact q i t
    rw [← Nat.add_assoc] at f3
    rw [← Nat.add_assoc]
    have key : p413_G q (k + i + t) (k + i) * p413_G q (k + i) k *
          (p413_qf q k * p413_qf q i * p413_qf q t) =
        p413_G q (k + i + t) k * p413_G q (i + t) i *
          (p413_qf q k * p413_qf q i * p413_qf q t) := by
      linear_combination (p413_G q (k + i + t) (k + i) * p413_qf q t) * f2 + f1
        - (p413_G q (k + i + t) k * p413_qf q k) * f4 - f3
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (p413_qf_ne q k) (p413_qf_ne q i)) (p413_qf_ne q t)) key
  · rw [p413_G_zero q (show k + j < k + i by omega), p413_G_zero q (show j < i by omega)]
    ring

theorem p413_sum_ext (f : ℕ → ℤ) (N1 N2 : ℕ) (h1 : ∀ i, N1 ≤ i → f i = 0)
    (h2 : ∀ i, N2 ≤ i → f i = 0) :
    ∑ i ∈ Finset.range N1, f i = ∑ i ∈ Finset.range N2, f i := by
  rcases Nat.le_total N1 N2 with h | h
  · exact Finset.sum_subset (Finset.range_mono h)
      (fun x _ hx => h1 x (by rw [Finset.mem_range] at hx; omega))
  · exact (Finset.sum_subset (Finset.range_mono h)
      (fun x _ hx => h2 x (by rw [Finset.mem_range] at hx; omega))).symm

/-- `q`-Vandermonde. -/
theorem p413_vand (q : ℕ) : ∀ A B K : ℕ, p413_G q (A + B) K =
    ∑ k ∈ Finset.range (K + 1),
      p413_G q A (K - k) * p413_G q B k * (q : ℤ) ^ (k * (A - (K - k))) := by
  intro A
  induction A with
  | zero =>
    intro B K
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp only [Nat.sub_self, p413_G_right, Nat.mul_zero, pow_zero, one_mul,
        mul_one, zero_add]
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [p413_G_zero q (show 0 < K - k by omega)]
      ring
  | succ A ih =>
    intro B K
    cases K with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, p413_G_right, Nat.zero_mul,
        pow_zero, mul_one]
    | succ K =>
      rw [show A + 1 + B = (A + B) + 1 by omega, p413_G_pascal, ih B K, ih B (K + 1)]
      rw [Finset.sum_range_succ _ (K + 1), Finset.sum_range_succ _ (K + 1)]
      have tw : ∀ k ∈ Finset.range (K + 1),
          p413_G q (A + 1) (K + 1 - k) * p413_G q B k *
              (q : ℤ) ^ (k * (A + 1 - (K + 1 - k))) =
            p413_G q A (K - k) * p413_G q B k * (q : ℤ) ^ (k * (A - (K - k))) +
            (q : ℤ) ^ (K + 1) * (p413_G q A (K + 1 - k) * p413_G q B k *
              (q : ℤ) ^ (k * (A - (K + 1 - k)))) := by
        intro k hk
        rw [Finset.mem_range] at hk
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hk)
        rw [show k + u + 1 - k = u + 1 by omega, show k + u - k = u by omega, p413_G_pascal,
          show A + 1 - (u + 1) = A - u by omega]
        by_cases h : u + 1 ≤ A
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [show u + 1 + t - u = t + 1 by omega, show u + 1 + t - (u + 1) = t by omega]
          ring
        · rw [p413_G_zero q (show A < u + 1 by omega)]
          ring
      rw [Finset.sum_congr rfl tw, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Nat.sub_self, Nat.sub_zero, p413_G_right]
      ring

theorem p413_vand2 (q A B K : ℕ) : p413_G q (A + B) K =
    ∑ i ∈ Finset.range (K + 1),
      p413_G q A i * p413_G q B (K - i) * (q : ℤ) ^ ((K - i) * (A - i)) := by
  rw [p413_vand q A B K]
  rw [← Finset.sum_range_reflect (fun i =>
    p413_G q A i * p413_G q B (K - i) * (q : ℤ) ^ ((K - i) * (A - i))) (K + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  show p413_G q A (K - i) * p413_G q B i * (q : ℤ) ^ (i * (A - (K - i))) =
    p413_G q A (K + 1 - 1 - i) * p413_G q B (K - (K + 1 - 1 - i)) *
      (q : ℤ) ^ ((K - (K + 1 - 1 - i)) * (A - (K + 1 - 1 - i)))
  rw [show K + 1 - 1 - i = K - i by omega, show K - (K - i) = i by omega]

theorem p413_vand3 (q A B K : ℕ) :
    ∑ x ∈ Finset.range (A + 1),
      p413_G q A x * (if x ≤ K then p413_G q B (K - x) else 0) *
        (q : ℤ) ^ ((A - x) * (K - x)) = p413_G q (A + B) K := by
  rw [p413_vand2 q A B K]
  rw [p413_sum_ext _ (A + 1) (K + 1)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [if_pos (show x ≤ K by omega), Nat.mul_comm]
  · intro i hi
    rw [p413_G_zero q (show A < i by omega)]
    ring
  · intro i hi
    rw [if_neg (show ¬ i ≤ K by omega)]
    ring

theorem p413_inner (q m s j k : ℕ) (hj : j ≤ m) :
    ∑ i ∈ Finset.range (j + 1),
      p413_G q j i * p413_G q i k * (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
        (q : ℤ) ^ ((j - i) * (s - i)) =
      p413_G q j k * (if k ≤ s then p413_G q (m - k) (s - k) else 0) := by
  by_cases hk : k ≤ j
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show k + j' + 1 = k + (j' + 1) from Nat.add_assoc k j' 1, Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range k), zero_add]
    · by_cases hks : k ≤ s
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hks
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [if_pos hks, show k + j' + M - k = j' + M by omega, show k + s' - k = s' by omega,
          ← p413_vand3 q j' M s', Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [show k + j' + M - (k + j') = M by omega,
          show k + s' - (k + x) = s' - x by omega,
          show k + j' - (k + x) = j' - x by omega, p413_tri]
        by_cases hx : x ≤ s'
        · rw [if_pos (show k + x ≤ k + s' by omega), if_pos hx]
          ring
        · rw [if_neg (show ¬ k + x ≤ k + s' by omega), if_neg hx]
          ring
      · rw [if_neg hks, mul_zero]
        apply Finset.sum_eq_zero
        intro x _
        rw [if_neg (show ¬ k + x ≤ s by omega)]
        ring
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [p413_G_zero q hi]
      ring
  · rw [p413_G_zero q (show j < k by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [p413_G_zero q (show i < k by omega)]
    ring

theorem p413_mu_zero (q : ℕ) : p413_mu q 0 = 1 := by
  unfold p413_mu
  rw [Nat.zero_mul, Nat.zero_div, pow_zero, pow_zero, mul_one]

theorem p413_mu_one (q : ℕ) : p413_mu q 1 = -1 := by
  show (-1 : ℤ) ^ 1 * (q : ℤ) ^ 0 = -1
  rw [pow_one, pow_zero, mul_one]

theorem p413_mu_succ (q l : ℕ) :
    p413_mu q (l + 2) = -((q : ℤ) ^ (l + 1) * p413_mu q (l + 1)) := by
  unfold p413_mu
  have e : (l + 2) * (l + 2 - 1) / 2 = (l + 1) * (l + 1 - 1) / 2 + (l + 1) := by
    have e0 : (l + 2) * (l + 2 - 1) = (l + 1) * (l + 1 - 1) + (l + 1) * 2 := by
      rw [show l + 2 - 1 = l + 1 by omega, show l + 1 - 1 = l by omega]
      ring
    rw [e0, Nat.add_mul_div_right _ _ (by omega)]
  rw [e, pow_add]
  ring

/-- The alternating sum of a row of Gaussian coefficients vanishes. -/
theorem p413_alt (q n : ℕ) :
    ∑ l ∈ Finset.range (n + 1 + 1), p413_mu q l * p413_G q (n + 1) l = 0 := by
  rw [Finset.sum_range_succ', p413_mu_zero, p413_G_right]
  have tw : ∀ l ∈ Finset.range (n + 1),
      p413_mu q (l + 1) * p413_G q (n + 1) (l + 1) =
        (fun i => -(p413_mu q (i + 1) * p413_G q n i)) (l + 1) -
          (fun i => -(p413_mu q (i + 1) * p413_G q n i)) l := by
    intro l _
    show _ = -(p413_mu q (l + 2) * p413_G q n (l + 1)) - -(p413_mu q (l + 1) * p413_G q n l)
    rw [p413_G_pascal, p413_mu_succ]
    ring
  rw [Finset.sum_congr rfl tw,
    Finset.sum_range_sub (fun i => -(p413_mu q (i + 1) * p413_G q n i))]
  show -(p413_mu q (n + 2) * p413_G q n (n + 1)) - -(p413_mu q 1 * p413_G q n 0) + 1 * 1 = 0
  rw [p413_G_zero q (Nat.lt_succ_self n), p413_G_right, p413_mu_one]
  ring

theorem p413_alt2 (q n : ℕ) :
    ∑ x ∈ Finset.range (n + 1), p413_G q n x * p413_mu q (n - x) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rw [Finset.sum_range_one, p413_G_right, Nat.sub_self, p413_mu_zero, if_pos rfl, mul_one]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    refine Eq.trans ?_ (p413_alt q n)
    rw [← Finset.sum_range_reflect (fun l => p413_mu q l * p413_G q (n + 1) l) (n + 1 + 1)]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    show p413_G q (n + 1) x * p413_mu q (n + 1 - x) =
      p413_mu q (n + 1 + 1 - 1 - x) * p413_G q (n + 1) (n + 1 + 1 - 1 - x)
    rw [show n + 1 + 1 - 1 - x = n + 1 - x by omega,
      p413_G_symm' q (show x ≤ n + 1 by omega), mul_comm]

theorem p413_mob (q r k : ℕ) :
    ∑ j ∈ Finset.range (r + 1), p413_G q r j * p413_mu q (r - j) * p413_G q j k =
      if k = r then 1 else 0 := by
  by_cases hk : k ≤ r
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show k + n + 1 = k + (n + 1) from Nat.add_assoc k n 1, Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range k), zero_add]
    · have tw : ∀ x ∈ Finset.range (n + 1),
          p413_G q (k + n) (k + x) * p413_mu q (k + n - (k + x)) * p413_G q (k + x) k =
            p413_G q (k + n) k * (p413_G q n x * p413_mu q (n - x)) := by
        intro x _
        rw [show k + n - (k + x) = n - x by omega]
        linear_combination p413_mu q (n - x) * p413_tri q k n x
      rw [Finset.sum_congr rfl tw, ← Finset.mul_sum, p413_alt2]
      cases n with
      | zero => rw [if_pos rfl, if_pos (show k = k + 0 from rfl), Nat.add_zero, p413_G_self, mul_one]
      | succ n =>
        rw [if_neg (Nat.succ_ne_zero n), if_neg (show ¬ k = k + (n + 1) by omega), mul_zero]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [p413_G_zero q hi]
      ring
  · rw [if_neg (show ¬ k = r by omega)]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [p413_G_zero q (show j < k by omega)]
    ring

/-- The identity in terms of natural-number indices. -/
theorem p413_core (q m s r a b : ℕ) (hsm : s ≤ m) (hrm : r ≤ m) (hrb : r ≤ b)
    (hab : a + r = b + (m - s)) :
    ∑ j ∈ Finset.range (r + 1), p413_G q r j * p413_mu q (r - j) *
      (∑ i ∈ Finset.range (j + 1),
        p413_G q j i * (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
          (q : ℤ) ^ ((j - i) * (s - i)) * p413_G q (a + i) b) =
    p413_G q (m - r) (m - s) * p413_G q a (b - r) * (q : ℤ) ^ (r * (m - s)) := by
  have step1 : ∑ j ∈ Finset.range (r + 1), p413_G q r j * p413_mu q (r - j) *
      (∑ i ∈ Finset.range (j + 1),
        p413_G q j i * (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
          (q : ℤ) ^ ((j - i) * (s - i)) * p413_G q (a + i) b) =
      ∑ k ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (r + 1),
        p413_G q a (b - k) * (q : ℤ) ^ (k * (a - (b - k))) *
          (p413_G q r j * p413_mu q (r - j) *
            ∑ i ∈ Finset.range (j + 1),
              p413_G q j i * p413_G q i k *
                (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
                  (q : ℤ) ^ ((j - i) * (s - i))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hv : ∀ i ∈ Finset.range (j + 1),
        p413_G q j i * (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
          (q : ℤ) ^ ((j - i) * (s - i)) * p413_G q (a + i) b =
        ∑ k ∈ Finset.range (b + 1),
          p413_G q j i * (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
            (q : ℤ) ^ ((j - i) * (s - i)) *
              (p413_G q a (b - k) * p413_G q i k * (q : ℤ) ^ (k * (a - (b - k)))) := by
      intro i _
      rw [p413_vand q a i b, Finset.mul_sum]
    rw [Finset.sum_congr rfl hv]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [step1]
  have step2 : ∀ k ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (r + 1),
        p413_G q a (b - k) * (q : ℤ) ^ (k * (a - (b - k))) *
          (p413_G q r j * p413_mu q (r - j) *
            ∑ i ∈ Finset.range (j + 1),
              p413_G q j i * p413_G q i k *
                (if i ≤ s then p413_G q (m - j) (s - i) else 0) *
                  (q : ℤ) ^ ((j - i) * (s - i))) =
      p413_G q a (b - k) * (q : ℤ) ^ (k * (a - (b - k))) *
        (if k ≤ s then p413_G q (m - k) (s - k) else 0) * (if k = r then 1 else 0) := by
    intro k _
    rw [← p413_mob q r k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [p413_inner q m s j k (by omega)]
    ring
  rw [Finset.sum_congr rfl step2,
    Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
  · rw [if_pos (rfl : r = r), mul_one, show a - (b - r) = m - s by omega]
    by_cases hrs : r ≤ s
    · rw [if_pos hrs, ← p413_G_symm' q (show s - r ≤ m - r by omega),
        show m - r - (s - r) = m - s by omega]
      ring
    · rw [if_neg hrs, p413_G_zero q (show m - r < m - s by omega)]
      ring
  · intro k _ hkr
    rw [if_neg hkr, mul_zero]

theorem p413_qb_nat (q n k : ℕ) : qb q (n : ℤ) (k : ℤ) = p413_G q n k := by
  unfold qb p413_G
  rw [if_pos ⟨Int.natCast_nonneg n, Int.natCast_nonneg k⟩, Int.toNat_natCast, Int.toNat_natCast]

theorem p413_qb_neg (q : ℕ) (n k : ℤ) (h : k < 0) : qb q n k = 0 := by
  unfold qb
  rw [if_neg (show ¬ (0 ≤ n ∧ 0 ≤ k) by omega)]

end Mo396107Corrected

open OMA.S_mo_396107 Mo396107Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_396107.main := by
  intro q v m s r hsm hmv hrm hrmv
  show ∑ j ∈ Finset.range (r + 1), qb q r j * Mob q r j * pi' q v m r s j =
    qb q ((m : ℤ) - r) ((m : ℤ) - s) * qb q ((v : ℤ) - s - r) ((v : ℤ) - m - r) *
      (q : ℤ) ^ (r * (m - s))
  rw [show (m : ℤ) - r = ((m - r : ℕ) : ℤ) by omega,
    show (m : ℤ) - s = ((m - s : ℕ) : ℤ) by omega,
    show (v : ℤ) - s - r = ((v - r - s : ℕ) : ℤ) by omega,
    show (v : ℤ) - m - r = ((v - m - r : ℕ) : ℤ) by omega,
    p413_qb_nat, p413_qb_nat]
  refine Eq.trans ?_ (p413_core q m s r (v - r - s) (v - m) hsm hrm (by omega) (by omega))
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [p413_qb_nat]
  show p413_G q r j * p413_mu q (r - j) * pi' q v m r s j = _
  congr 1
  unfold pi'
  apply Finset.sum_congr rfl
  intro i hi
  rw [p413_qb_nat, show (v : ℤ) - r - s + i = ((v - r - s + i : ℕ) : ℤ) by omega,
    show (v : ℤ) - m = ((v - m : ℕ) : ℤ) by omega, p413_qb_nat]
  by_cases his : i ≤ s
  · rw [if_pos his, show (m : ℤ) - j = ((m - j : ℕ) : ℤ) by omega,
      show (s : ℤ) - i = ((s - i : ℕ) : ℤ) by omega, p413_qb_nat]
  · rw [if_neg his, p413_qb_neg q _ _ (show (s : ℤ) - i < 0 by omega)]
