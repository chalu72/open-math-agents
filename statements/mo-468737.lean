import Mathlib

/-!
# Sixth-power sums of triples of odd primes

Source: https://mathoverflow.net/questions/468737
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We state the proposed distinctness of sums of three
prime sixth powers for all odd primes: for every bound N, the sums over
the odd primes below N are distinct. The three indices are strictly increasing, so each
three-element subset contributes one sum.

Corrected statement, following issue 122064: the conjecture is stated for all odd primes (the bound 42
becomes a parameter N; the two length conjuncts, which were specific to 42, are dropped).
The corrected statement is false; see the disproof file.
-/

namespace OMA.S_mo_468737

def primes (N : ℕ) : List ℕ := (List.range N).filter fun n => decide (3 ≤ n ∧ n.Prime)

def encoded (N : ℕ) : List ℕ :=
  (primes N).flatMap fun a =>
    ((primes N).filter fun b => decide (a < b)).flatMap fun b =>
      ((primes N).filter fun c => decide (b < c)).map fun c => a^6+b^6+c^6

theorem main : ∀ N : ℕ, (encoded N).Nodup := by
  sorry

end OMA.S_mo_468737