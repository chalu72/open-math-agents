import Mathlib

namespace OMA.S_oeis_a363412

/-- The kth factor 1 + k√(-3) in Bala's product. -/
def factor (k : ℕ) : Zsqrtd (-3) := ⟨1, k⟩

/-- The factor at zero is 1, so it can be omitted. -/
def P (n : ℕ) : Zsqrtd (-3) := ∏ i ∈ Finset.range n, factor (i + 1)

/-- The coefficient of √(-3), equal to the imaginary part divided by √3. -/
def b (n : ℕ) : ℤ := (P n).im

/-- A precise form of oscillation, excluding zero as a high-divisibility witness. -/
def Oscillates (p : ℕ) : Prop :=
  (∀ t : ℕ, ∃ n ≥ t, ¬ (p : ℤ) ∣ b n) ∧
  (∀ t k : ℕ, ∃ n ≥ t, b n ≠ 0 ∧ (p : ℤ)^k ∣ b n)

/-- The conjectured classification of the primes for A363412 (https://oeis.org/A363412).

Strengthened statement: the entry's type 2 primes are those whose valuation grows linearly, and its comment (i) says
v_2(a(n)) ~ n/2. `main` gets a fourth conjunct with this claim for p = 2:
`Filter.Tendsto (fun n => (padicValInt 2 (b n) : ℝ) / n) Filter.atTop (nhds (1 / 2))`. The three original conjuncts are
unchanged. Comment (ii), v_p(a(n)) ~ n/(p - 1) for p ≡ 1 (mod 6), is not stated.
-/
theorem main : ∀ p : ℕ, p.Prime →
    (∃ n : ℕ, b n ≠ 0 ∧ (p : ℤ) ∣ b n) ∧
    (Oscillates p ↔ p = 3 ∨ p % 6 = 5) ∧
    ((p ≠ 3 ∧ p % 6 ≠ 5) →
      ∀ k : ℕ, ∃ t : ℕ, ∀ n ≥ t, (p : ℤ)^k ∣ b n) ∧
    (p = 2 →
      Filter.Tendsto (fun n : ℕ => (padicValInt 2 (b n) : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2))) := by
  sorry

end OMA.S_oeis_a363412
