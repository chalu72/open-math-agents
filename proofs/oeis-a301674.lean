import OMAStatements.S_oeis_a301674
import Mathlib

/-!
# A301674: Mathar's closed form for n ≥ 2, proved

Outline.
* `Gs w n = Σ_k w(k) (-1)^(n-k) C(k, n-k)` satisfies, by Pascal's rule,
  `Gs w (n+2) = Gs w' (n+1) - Gs w' n` with `w'(k) = w(k+1)` (`G_step`). For `w = 1` this is
  `T(n+2) = T(n+1) - T(n)`, and for `w(k) = k` (the sequence A076118)
  `B(n+2) = B(n+1) + T(n+1) - B(n) - T(n)`.
* Hence `T` has period 6 (1, 1, 0, -1, -1, 0) and `3 B(n)` is `n, 2n+1, n+1, -n, -2n-1, -n-1`
  according to `n mod 6` (`TB`).
* With these values the right-hand side of the identity is `R(n)`: `36n-18, 42n+12, 42n-12,
  36n+18, 42n-24, 42n+24` according to `n mod 6`, and `9 a(n) = R(n)` for `n ≥ 2` follows from the
  linear recurrence of `a` by induction (`a_form`).
-/

namespace A301674Corrected

open OMA.S_oeis_a301674

/-- The weighted alternating diagonal sum of Pascal's triangle. -/
def Gs (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), w k * (-1) ^ (n - k) * (Nat.choose k (n - k) : ℤ)

/-- Pascal's rule for the diagonal sums. -/
lemma G_step (w : ℕ → ℤ) (n : ℕ) :
    Gs w (n + 2) = Gs (fun k => w (k + 1)) (n + 1) - Gs (fun k => w (k + 1)) n := by
  unfold Gs
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ _ (n + 1),
    Finset.sum_range_succ (fun k => w (k + 1) * (-1) ^ (n + 1 - k) * (Nat.choose k (n + 1 - k) : ℤ)) (n + 1)]
  have hz : w 0 * (-1) ^ (n + 2 - 0) * (Nat.choose 0 (n + 2 - 0) : ℤ) = 0 := by simp
  have hl : w (n + 1 + 1) * (-1) ^ (n + 2 - (n + 1 + 1)) * (Nat.choose (n + 1 + 1) (n + 2 - (n + 1 + 1)) : ℤ)
      = w (n + 1 + 1) := by simp
  have hr : w (n + 1 + 1) * (-1) ^ (n + 1 - (n + 1)) * (Nat.choose (n + 1) (n + 1 - (n + 1)) : ℤ)
      = w (n + 1 + 1) := by simp
  rw [hz, hl, hr]
  have key : ∑ k ∈ Finset.range (n + 1),
        w (k + 1) * (-1) ^ (n + 2 - (k + 1)) * (Nat.choose (k + 1) (n + 2 - (k + 1)) : ℤ) =
      ∑ k ∈ Finset.range (n + 1), w (k + 1) * (-1) ^ (n + 1 - k) * (Nat.choose k (n + 1 - k) : ℤ) -
      ∑ k ∈ Finset.range (n + 1), w (k + 1) * (-1) ^ (n - k) * (Nat.choose k (n - k) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    rw [show n + 2 - (k + 1) = (n - k) + 1 by omega, show n + 1 - k = (n - k) + 1 by omega,
      Nat.choose_succ_succ, pow_succ]
    push_cast
    ring
  rw [key]
  ring

lemma G_add (u v : ℕ → ℤ) (n : ℕ) : Gs (fun k => u k + v k) n = Gs u n + Gs v n := by
  simp [Gs, add_mul, Finset.sum_add_distrib]

/-- The unweighted sum: period 6. -/
def T (n : ℕ) : ℤ := Gs (fun _ => 1) n

lemma B_eq (n : ℕ) : A076118 n = Gs (fun k => (k : ℤ)) n := rfl

lemma T_step (n : ℕ) : T (n + 2) = T (n + 1) - T n := G_step _ n

lemma B_step (n : ℕ) : A076118 (n + 2) = A076118 (n + 1) + T (n + 1) - (A076118 n + T n) := by
  rw [B_eq, B_eq, B_eq, G_step]
  have e : (fun k : ℕ => (((k + 1 : ℕ) : ℤ))) = fun k : ℕ => (k : ℤ) + 1 := by
    funext k; push_cast; rfl
  rw [e, G_add, G_add]
  rfl

def tf (n : ℕ) : ℤ :=
  if n % 6 = 0 then 1 else if n % 6 = 1 then 1 else if n % 6 = 2 then 0
  else if n % 6 = 3 then -1 else if n % 6 = 4 then -1 else 0

def bf (n : ℕ) : ℤ :=
  if n % 6 = 0 then n else if n % 6 = 1 then 2 * n + 1 else if n % 6 = 2 then n + 1
  else if n % 6 = 3 then -n else if n % 6 = 4 then -2 * n - 1 else -n - 1

lemma TB (n : ℕ) : T n = tf n ∧ T (n + 1) = tf (n + 1) ∧ 3 * A076118 n = bf n ∧
    3 * A076118 (n + 1) = bf (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [T, A076118, Gs, tf, bf, Finset.sum_range_succ]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hT : T (n + 2) = tf (n + 2) := by
      rw [T_step, h2, h1]
      have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      have e1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
      have e2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
      rcases h6 with h | h | h | h | h | h <;> rw [h] at e1 e2 <;> simp [tf, h, e1, e2]
    have hB : 3 * A076118 (n + 2) = bf (n + 2) := by
      rw [B_step]
      have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      have e1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
      have e2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
      rw [h1] at *
      rw [h2] at *
      rcases h6 with h | h | h | h | h | h <;> rw [h] at e1 e2 <;>
        simp [tf, bf, h, e1, e2] at h3 h4 ⊢ <;> linarith
    exact ⟨h2, hT, h4, hB⟩

/-- The closed form of 9 a(n), by the residue of n modulo 6. -/
def R (n : ℕ) : ℤ :=
  if n % 6 = 0 then 36 * n - 18 else if n % 6 = 1 then 42 * n + 12 else if n % 6 = 2 then 42 * n - 12
  else if n % 6 = 3 then 36 * n + 18 else if n % 6 = 4 then 42 * n - 24 else 42 * n + 24

lemma a_form : ∀ n : ℕ, 2 ≤ n → 9 * a n = R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 9 with h9 | h9
    · interval_cases n <;> simp [a, R]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have i8 := ih (m + 8) (by omega) (by omega)
      have i6 := ih (m + 6) (by omega) (by omega)
      have i5 := ih (m + 5) (by omega) (by omega)
      have i3 := ih (m + 3) (by omega) (by omega)
      have i2 := ih (m + 2) (by omega) (by omega)
      rw [a]
      have h6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      have e2 : (m + 2) % 6 = (m % 6 + 2) % 6 := by omega
      have e3 : (m + 3) % 6 = (m % 6 + 3) % 6 := by omega
      have e5 : (m + 5) % 6 = (m % 6 + 5) % 6 := by omega
      have e6 : (m + 6) % 6 = (m % 6 + 6) % 6 := by omega
      have e8 : (m + 8) % 6 = (m % 6 + 8) % 6 := by omega
      have e9 : (m + 9) % 6 = (m % 6 + 9) % 6 := by omega
      rcases h6 with h | h | h | h | h | h <;> rw [h] at e2 e3 e5 e6 e8 e9 <;>
        simp [R, e2, e3, e5, e6, e8, e9] at i8 i6 i5 i3 i2 ⊢ <;> linarith


end A301674Corrected

open OMA.S_oeis_a301674 A301674Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a301674.main := by
  intro n hn
  rw [a_form n hn]
  have hB := (TB n).2.2.2
  have hs : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]; simp [Nat.even_iff.mp he]
    · rw [ho.neg_one_pow]; simp [Nat.odd_iff.mp ho]
  have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  have e1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
  have p2 : n % 2 = (n % 6) % 2 := by omega
  have p3 : n % 3 = (n % 6) % 3 := by omega
  have q3 : (n - 1) % 3 = (n % 6 + 5) % 3 := by omega
  rw [hs]
  rcases h6 with h | h | h | h | h | h <;> rw [h] at e1 p2 p3 q3 <;>
    simp [R, bf, A049347, h, e1, p2, p3, q3] at hB ⊢ <;> linarith
