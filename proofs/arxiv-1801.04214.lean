import OMAStatements.S_arxiv_1801_04214

import Mathlib

/-!
# arXiv:1801.04214, the lemma of the subsection "Reciprocal study": units `1 + p^ρ (X + Y √m)`

The norm N of η satisfies N - 1 = p^ρ (2X + p^ρ (X² - m Y²)). N = -1 is impossible since p^ρ ≥ 4 does not divide 2;
N = 1 gives p^ρ | X for odd p and 2^(ρ-1) | X for p = 2, and the stated equation with b = Y.
-/

namespace Arxiv180104214Corrected
open OMA.S_arxiv_1801_04214

theorem arxiv1801_norm_mk (m x y : ℤ) :
    IsUnit (⟨x, y⟩ : ℤ√m) ↔ (x * x - m * y * y = 1 ∨ x * x - m * y * y = -1) := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def]

theorem arxiv1801_not_neg (D t : ℤ) (hD : 4 ≤ D) (h : D * t = -2) : False := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · nlinarith
  · subst ht; simp at h
  · nlinarith

theorem arxiv1801_four (p r : ℕ) (hp : p.Prime) : (4 : ℤ) ≤ (p : ℤ) ^ (r + 2) := by
  have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ r := one_le_pow₀ (by linarith)
  calc (4 : ℤ) ≤ 1 * (2 * 2) := by norm_num
    _ ≤ (p : ℤ) ^ r * ((p : ℤ) * (p : ℤ)) := by
        apply mul_le_mul h1 (mul_le_mul h2 h2 (by norm_num) (by linarith)) (by norm_num) (by linarith)
    _ = (p : ℤ) ^ (r + 2) := by ring

theorem arxiv1801_coprime (p ρ : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    IsCoprime ((p : ℤ) ^ ρ) 2 := by
  have hc : Nat.Coprime (p ^ ρ) 2 :=
    Nat.Coprime.pow_left ρ ((Nat.coprime_primes hp Nat.prime_two).mpr h2)
  have := Nat.isCoprime_iff_coprime.mpr hc
  push_cast at this
  exact this

end Arxiv180104214Corrected

open OMA.S_arxiv_1801_04214 Arxiv180104214Corrected in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04214.main := by
  intro p ρ m X Y hp hρ _
  obtain ⟨r, rfl⟩ : ∃ r, ρ = r + 2 := ⟨ρ - 2, by omega⟩
  have e1 : r + 2 - 1 = r + 1 := by omega
  have e2 : 2 * (r + 2) - 2 = 2 * r + 2 := by omega
  simp only [e1, e2]
  rw [arxiv1801_norm_mk]
  have h4 := arxiv1801_four p r hp
  have hne : (p : ℤ) ^ (r + 2) ≠ 0 := by positivity
  constructor
  · rintro (h | h)
    · have h0 : (p : ℤ) ^ (r + 2) * (2 * X + (p : ℤ) ^ (r + 2) * (X ^ 2 - m * Y ^ 2)) = 0 := by
        linear_combination h
      have h1 : 2 * X + (p : ℤ) ^ (r + 2) * (X ^ 2 - m * Y ^ 2) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hne
      by_cases h2 : p = 2
      · subst h2
        push_cast at h1
        have h3 : (2 : ℤ) * (X + 2 ^ (r + 1) * (X ^ 2 - m * Y ^ 2)) = 0 := by
          linear_combination h1
        have hX : X = -(2 ^ (r + 1) * (X ^ 2 - m * Y ^ 2)) := by
          linear_combination (mul_eq_zero.mp h3).resolve_left two_ne_zero
        refine ⟨-(X ^ 2 - m * Y ^ 2), Y, rfl, ?_, ?_⟩
        · simp only [if_true]
          linear_combination hX
        · simp only [if_true]
          linear_combination (-(X - 2 ^ (r + 1) * (X ^ 2 - m * Y ^ 2))) * hX
      · have hd : (p : ℤ) ^ (r + 2) ∣ 2 * X :=
          ⟨-(X ^ 2 - m * Y ^ 2), by linear_combination h1⟩
        obtain ⟨a, ha⟩ := (arxiv1801_coprime p (r + 2) hp h2).dvd_of_dvd_mul_left hd
        subst ha
        have h5 : (p : ℤ) ^ (r + 2) * (2 * a + (((p : ℤ) ^ (r + 2) * a) ^ 2 - m * Y ^ 2)) = 0 := by
          linear_combination h1
        have h6 := (mul_eq_zero.mp h5).resolve_left hne
        refine ⟨a, Y, rfl, ?_, ?_⟩
        · simp only [if_neg h2]
        · simp only [if_neg h2]
          linear_combination h6
    · exact (arxiv1801_not_neg _ (2 * X + (p : ℤ) ^ (r + 2) * (X ^ 2 - m * Y ^ 2)) h4
        (by linear_combination h)).elim
  · rintro ⟨a, b, rfl, hX, hE⟩
    left
    by_cases h2 : p = 2
    · subst h2
      simp only [if_true] at hX hE
      subst hX
      push_cast
      linear_combination (2 : ℤ) ^ (2 * r + 4) * hE
    · simp only [if_neg h2] at hX hE
      subst hX
      linear_combination (p : ℤ) ^ (2 * r + 4) * hE
