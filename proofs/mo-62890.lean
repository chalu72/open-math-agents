import OMAStatements.S_mo_62890

import Mathlib

/-!
# MathOverflow 62890: a cycle of equations x_i + x_{i+1} = b_i over ZMod 2 with an odd number of b_i = 1 is unsatisfiable

Summing the equations around the cycle gives 0 on the left and the number of b_i = 1 on the right.
-/

namespace MO62890Corrected
open OMA.S_mo_62890

theorem p101_succ_mod_inj (k : ℕ) (i j : ℕ) (hi : i < k) (hj : j < k)
    (h : (i + 1) % k = (j + 1) % k) : i = j := by
  rcases Nat.lt_or_ge (i + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge (j + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show j + 1 = k by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show i + 1 = k by omega, Nat.mod_self] at h; omega
  · omega

theorem p101_zmod2_boole (c : ZMod 2) : c = if c = 1 then 1 else 0 := by
  revert c; decide

end MO62890Corrected

open OMA.S_mo_62890 MO62890Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_62890.main := by
  intro k hk b hodd hex
  obtain ⟨x, hx⟩ := hex
  let f : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact p101_succ_mod_inj k i.val j.val i.isLt j.isLt (congrArg Fin.val h)
  have hrot : (∑ i : Fin k, x (f i)) = ∑ i : Fin k, x i :=
    Equiv.sum_comp (Equiv.ofBijective f hinj.bijective_of_finite) x
  have hsum : (∑ i : Fin k, b i) = ∑ i : Fin k, (x i + x (f i)) :=
    Finset.sum_congr rfl (fun i _ => (hx i).symm)
  rw [Finset.sum_add_distrib, hrot, ← two_mul,
    show (2 : ZMod 2) = 0 from rfl, zero_mul] at hsum
  have hb : (∑ i : Fin k, b i) = ∑ i : Fin k, (if b i = 1 then (1 : ZMod 2) else 0) :=
    Finset.sum_congr rfl (fun i _ => p101_zmod2_boole (b i))
  rw [hb, Finset.sum_boole] at hsum
  obtain ⟨m, hm⟩ := hodd
  rw [hm] at hsum
  push_cast at hsum
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add] at hsum
  exact absurd hsum (by decide)
