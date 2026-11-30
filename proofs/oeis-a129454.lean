import OMAStatements.S_oeis_a129454

import Mathlib

/-!
# OEIS A129454: the exponent of p in the product of gcd(i, j, k) over 1 ≤ i, j, k ≤ n - 1

The exponent of `p` in a nonzero `g` is the number of `i ≥ 1` with `p^i ∣ g`. Summing over all
triples and exchanging the sums, the exponent of `p` in the product is the sum over `i` of the
number of triples all of whose entries are divisible by `p^i`, which is `((n-1)/p^i)^3`.
-/

namespace A129454Corrected
open OMA.S_oeis_a129454


lemma gcd_ne_zero {N : ℕ} (v : Fin 3 → Fin N) : tupleGCD v ≠ 0 := by
  unfold tupleGCD
  intro h
  rw [Finset.gcd_eq_zero_iff] at h
  have := h 0 (Finset.mem_univ _)
  omega

lemma dvd_gcd_iff' {N : ℕ} (d : ℕ) (v : Fin 3 → Fin N) :
    d ∣ tupleGCD v ↔ ∀ j, d ∣ (v j).val + 1 := by
  unfold tupleGCD
  rw [Finset.dvd_gcd_iff]
  simp

lemma gcd_le {N : ℕ} (v : Fin 3 → Fin N) : tupleGCD v ≤ N := by
  have h : tupleGCD v ∣ (v 0).val + 1 := (dvd_gcd_iff' _ v).mp dvd_rfl 0
  have h1 := Nat.le_of_dvd (by omega) h
  have h2 := (v 0).isLt
  omega

/-- The exponent of `p` in `g` is the number of `i ≥ 1` with `p^i ∣ g`. -/
lemma fact_eq_card (g n p : ℕ) (hp : p.Prime) (hg : g ≠ 0) (hgn : g < n) :
    g.factorization p = ((Finset.Ico 1 (n + 1)).filter (fun i => p ^ i ∣ g)).card := by
  have hf : g.factorization p < n := lt_trans (Nat.factorization_lt p hg) hgn
  have e : (Finset.Ico 1 (n + 1)).filter (fun i => p ^ i ∣ g) =
      Finset.Ico 1 (g.factorization p + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rw [hp.pow_dvd_iff_le_factorization hg]
    omega
  rw [e, Nat.card_Ico]
  omega

lemma count_mult (N d : ℕ) :
    (Finset.univ.filter (fun x : Fin N => d ∣ x.val + 1)).card = N / d := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun e => if d ∣ e + 1 then 1 else 0) N,
    ← Finset.card_filter, Nat.card_multiples]

lemma count_tuples (N d : ℕ) :
    (Finset.univ.filter (fun v : Fin 3 → Fin N => ∀ j, d ∣ (v j).val + 1)).card = (N / d) ^ 3 := by
  have e : Finset.univ.filter (fun v : Fin 3 → Fin N => ∀ j, d ∣ (v j).val + 1) =
      Fintype.piFinset (fun _ : Fin 3 => Finset.univ.filter (fun x : Fin N => d ∣ x.val + 1)) := by
    ext v
    simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset]
  simp [count_mult]

end A129454Corrected

open OMA.S_oeis_a129454 A129454Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a129454.main := by
  intro n p hp
  unfold table
  rw [Nat.factorization_prod (fun v _ => gcd_ne_zero v), Finsupp.finsetSum_apply]
  have h1 : ∀ v : Fin 3 → Fin (n - 1), (tupleGCD v).factorization p =
      ((Finset.Ico 1 (n + 1)).filter (fun i => p ^ i ∣ tupleGCD v)).card := fun v =>
    fact_eq_card _ n p hp (gcd_ne_zero v) (by
      have h2 := gcd_le v
      have h3 := (v 0).isLt
      omega)
  simp only [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter, ← count_tuples (n - 1) (p ^ i)]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact dvd_gcd_iff' (p ^ i) v

