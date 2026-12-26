import OMAStatements.S_mo_468737

import Mathlib

/-!
# Sums of sixth powers of three distinct odd primes are not always distinct

379^6 + 2837^6 + 4253^6 = 1237^6 + 2531^6 + 4283^6 = 6439348632246439512459, and 379, 1237, 2531, 2837, 4253, 4283
are six different odd primes. Hence `encoded 4284` contains this number twice: once in the part of the list
belonging to a = 379 and once in the part belonging to a = 1237, so it is not `Nodup`
(`List.nodup_flatMap` gives pairwise disjointness of the parts). Nothing about the list itself is evaluated;
the primality facts and the equality are by `norm_num`.
-/

namespace Mo468737Corrected
open OMA.S_mo_468737

/-- Membership in the list of odd primes below `N`. -/
theorem p371_mem_primes (N p : ℕ) :
    p ∈ OMA.S_mo_468737.primes N ↔ p < N ∧ 3 ≤ p ∧ Nat.Prime p := by
  unfold OMA.S_mo_468737.primes
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- For members `b < c` of the list with `a < b`, the sum `a ^ 6 + b ^ 6 + c ^ 6` occurs in the
inner list that `encoded N` attaches to the first element `a`. -/
theorem p371_mem_inner (N a b c : ℕ) (hb : b ∈ OMA.S_mo_468737.primes N)
    (hc : c ∈ OMA.S_mo_468737.primes N) (hab : a < b) (hbc : b < c) :
    a ^ 6 + b ^ 6 + c ^ 6 ∈
      (((OMA.S_mo_468737.primes N).filter fun b => decide (a < b)).flatMap fun b =>
        ((OMA.S_mo_468737.primes N).filter fun c => decide (b < c)).map fun c =>
          a ^ 6 + b ^ 6 + c ^ 6) := by
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true hab⟩, ?_⟩
  rw [List.mem_map]
  exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hbc⟩, rfl⟩

/-- A `flatMap` in which two different members of the outer list have a common element in their
inner lists has a repeated entry. -/
theorem p371_not_nodup {α β : Type} (l : List α) (f : α → List β) (a b : α) (s : β)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hsa : s ∈ f a) (hsb : s ∈ f b) :
    ¬ (l.flatMap f).Nodup := by
  intro h
  rw [List.nodup_flatMap] at h
  have : Std.Symm (Function.onFun List.Disjoint f) := ⟨fun _ _ hxy => List.Disjoint.symm hxy⟩
  have hd : List.Disjoint (f a) (f b) := List.Pairwise.forall h.2 ha hb hab
  exact List.disjoint_left.mp hd hsa hsb

theorem p371_prime_379 : Nat.Prime 379 := by norm_num

theorem p371_prime_2837 : Nat.Prime 2837 := by norm_num

theorem p371_prime_4253 : Nat.Prime 4253 := by norm_num

theorem p371_prime_1237 : Nat.Prime 1237 := by norm_num

theorem p371_prime_2531 : Nat.Prime 2531 := by norm_num

theorem p371_prime_4283 : Nat.Prime 4283 := by norm_num

/-- The two sums of sixth powers agree. -/
theorem p371_sum_eq : 1237 ^ 6 + 2531 ^ 6 + 4283 ^ 6 = 379 ^ 6 + 2837 ^ 6 + 4253 ^ 6 := by
  norm_num

/-- The list `encoded 4284` has a repeated entry: `379 ^ 6 + 2837 ^ 6 + 4253 ^ 6` occurs both in
the inner list of `379` and in the inner list of `1237`. -/
theorem p371_not_nodup_4284 : ¬ (OMA.S_mo_468737.encoded 4284).Nodup := by
  unfold OMA.S_mo_468737.encoded
  refine p371_not_nodup _ _ 379 1237 (379 ^ 6 + 2837 ^ 6 + 4253 ^ 6) ?_ ?_ (by norm_num) ?_ ?_
  · exact (p371_mem_primes 4284 379).mpr ⟨by norm_num, by norm_num, p371_prime_379⟩
  · exact (p371_mem_primes 4284 1237).mpr ⟨by norm_num, by norm_num, p371_prime_1237⟩
  · exact p371_mem_inner 4284 379 2837 4253
      ((p371_mem_primes 4284 2837).mpr ⟨by norm_num, by norm_num, p371_prime_2837⟩)
      ((p371_mem_primes 4284 4253).mpr ⟨by norm_num, by norm_num, p371_prime_4253⟩)
      (by norm_num) (by norm_num)
  · rw [← p371_sum_eq]
    exact p371_mem_inner 4284 1237 2531 4283
      ((p371_mem_primes 4284 2531).mpr ⟨by norm_num, by norm_num, p371_prime_2531⟩)
      ((p371_mem_primes 4284 4283).mpr ⟨by norm_num, by norm_num, p371_prime_4283⟩)
      (by norm_num) (by norm_num)

end Mo468737Corrected

open OMA.S_mo_468737 Mo468737Corrected in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468737.main) := by
  intro h
  exact p371_not_nodup_4284 (h 4284)
