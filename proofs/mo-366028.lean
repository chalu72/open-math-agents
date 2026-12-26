import OMAStatements.S_mo_366028

import Mathlib

/-!
# Horses on a circular track: a solution for every number n of horses

Key lemma: for every n there are n distinct positive integers w_1, ..., w_n such that w_i - w_j divides w_i
for all i ≠ j. Induction: from a family w with product L pass to the family L, w_1 + L, ..., w_n + L.
Indeed (w_i + L) - (w_j + L) = w_i - w_j divides w_i and w_i divides L; (w_i + L) - L = w_i divides w_i + L;
L - (w_i + L) = -w_i divides L; and w_i + L > L, so the new speeds are distinct.
With the speeds v_i = w_i: if w_i = (w_i - w_j) c and (w_i - w_j) t = k is an integer, then w_i t = c k is an
integer. The hypothesis 0 ≤ t is not needed.
-/

namespace Mo366028Corrected
open OMA.S_mo_366028

/-- For every `n` there are `n` pairwise distinct positive integers such that the difference of
any two of them divides the first one.  Induction: from a family `w` with product `L` pass to
`L` together with all `w i + L`. -/
theorem p375_family (n : ℕ) :
    ∃ w : Fin n → ℕ, Function.Injective w ∧ (∀ i, 0 < w i) ∧
      ∀ i j, i ≠ j → ∃ c : ℤ, (w i : ℤ) = ((w i : ℤ) - (w j : ℤ)) * c := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨w, hinj, hpos, hdiv⟩ := ih
    have hL : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
    have hdvd : ∀ i, ∃ d : ℤ, ((∏ i, w i : ℕ) : ℤ) = (w i : ℤ) * d := by
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem w (Finset.mem_univ i)
      exact ⟨(d : ℤ), by rw [hd, Nat.cast_mul]⟩
    refine ⟨Fin.cons (∏ i, w i) (fun i => w i + ∏ i, w i), ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, fun a b h => hinj (Nat.add_right_cancel h)⟩
      rintro ⟨i, hi⟩
      have hi' : w i + ∏ i, w i = ∏ i, w i := hi
      have := hpos i
      omega
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact hL
      · rw [Fin.cons_succ]
        omega
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact absurd rfl h
      · intro _
        obtain ⟨d, hd⟩ := hdvd j
        refine ⟨-d, ?_⟩
        rw [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, hd]
        ring
      · intro _
        obtain ⟨d, hd⟩ := hdvd i
        refine ⟨1 + d, ?_⟩
        rw [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, hd]
        ring
      · intro h
        have hij : i ≠ j := fun e => h (congrArg Fin.succ e)
        obtain ⟨c, hc⟩ := hdiv i j hij
        obtain ⟨d, hd⟩ := hdvd i
        refine ⟨c * (1 + d), ?_⟩
        rw [Fin.cons_succ, Fin.cons_succ, Nat.cast_add, Nat.cast_add, hd]
        linear_combination (1 + d) * hc

end Mo366028Corrected

open OMA.S_mo_366028 Mo366028Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_366028.main := by
  intro n
  obtain ⟨w, hinj, hpos, hdiv⟩ := p375_family n
  refine ⟨fun i => (w i : ℝ), fun a b h => hinj (Nat.cast_injective h),
    fun i => Nat.cast_pos.mpr (hpos i), ?_⟩
  intro i j hij t _ hk
  obtain ⟨k, hk⟩ := hk
  obtain ⟨c, hc⟩ := hdiv i j hij
  have hk' : (w i : ℝ) * t - (w j : ℝ) * t = (k : ℝ) := hk
  have hc' : (w i : ℝ) = ((w i : ℝ) - (w j : ℝ)) * (c : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hc
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
    exact h
  refine ⟨c * k, ?_⟩
  show (w i : ℝ) * t = ((c * k : ℤ) : ℝ)
  rw [Int.cast_mul]
  linear_combination t * hc' + (c : ℝ) * hk'
