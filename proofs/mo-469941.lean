import OMAStatements.S_mo_469941

import Mathlib

/-!
# 3 is a cubic residue modulo p exactly when 3 ∣ M, where 4p = L² + 27M² (all primes p ≡ 1 mod 3)

Let χ be a cubic character of ZMod p with complex values, ω a primitive cube root of unity, J = J(χ,χ).
1. From Mathlib's Jacobi-sum lemmas: J · conj J = p and J = -1 + z(ω - 1)² with z ∈ ℤ[ω]. Writing J = A + Bω
   gives integers L' = 2A - B ≡ 1 (mod 3) and e = B/3 with L'² + 27e² = 4p.
2. E = 1 + χ + χ⁻¹ is 3 times the indicator of χ = 1. Expanding Σ E(x)E(y)E(1 - x - y) into Jacobi sums gives
   27 N = p² + 3p + 15 - 4L', where N is the number of pairs (x, y) with x, y and 1 - x - y nonzero cubes.
3. The map (x, y) ↦ (y, 1 - x - y) permutes these pairs and has order 3; its only possible fixed point is
   x = y = 1/3, which is counted exactly when 3 is a cube. So N ≡ 1 (mod 3) if 3 is a cube and N ≡ 0 otherwise.
4. Arithmetic modulo 81 in step 2 gives N ≡ 1 + 2e² (mod 3). Hence 3 is a cube iff 3 ∣ e.
5. χ(a) = 1 iff a is a cube (the unit group is cyclic). The representation 4p = L² + 27M² is unique up to
   signs (an elementary identity and the primality of p), so M² = e² for the given L, M.
This is the analogue for 3 of the classical argument that 2 is a cubic residue iff L is even (swap symmetry
of x + y = 1). No cubic reciprocity and no unique factorisation in ℤ[ω] are used.
-/

namespace Mo469941Corrected
open OMA.S_mo_469941

/-! ### Module 1: a cubic character `χ` (`χ ^ 3 = 1`, `χ ≠ 1`) and the function `E = 1 + χ + χ⁻¹` -/

theorem p369_val_cube {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1)
    {x : F} (hx : x ≠ 0) : χ x ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by norm_num) x, h3, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

theorem p369_sq_eq_inv {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1) :
    χ * χ = χ⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow_two, ← pow_succ]
  exact h3

theorem p369_inv_sq_eq {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1) :
    χ⁻¹ * χ⁻¹ = χ := by
  rw [← mul_inv, p369_sq_eq_inv χ h3, inv_inv]

theorem p369_neg_one {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1) :
    χ (-1) = 1 := by
  have h := p369_val_cube χ h3 (x := (-1 : F)) (neg_ne_zero.mpr one_ne_zero)
  rw [← map_pow] at h
  rwa [show ((-1 : F)) ^ 3 = -1 by ring] at h

/-- `E x = 1 x + χ x + χ⁻¹ x`, three times the indicator of `χ x = 1`. -/
noncomputable def p369_E {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (x : F) : ℂ :=
  (1 : MulChar F ℂ) x + χ x + χ⁻¹ x

theorem p369_E_eq {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1) (x : F) :
    p369_E χ x = if χ x = 1 then 3 else 0 := by
  unfold p369_E
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MulChar.map_zero, MulChar.map_zero, MulChar.map_zero, if_neg zero_ne_one]
    ring
  · have hz := p369_val_cube χ h3 hx
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), MulChar.inv_apply_eq_inv']
    have hinv : (χ x)⁻¹ = χ x ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hz)
    rw [hinv]
    split_ifs with h
    · rw [h]; norm_num
    · have h0 : (χ x - 1) * (1 + χ x + χ x ^ 2) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd (sub_eq_zero.mp h') h
      · exact h'

theorem p369_sum_E {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h1 : χ ≠ 1) :
    ∑ x : F, p369_E χ x = (Fintype.card F : ℂ) - 1 := by
  classical
  unfold p369_E
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, MulChar.sum_one_eq_card_units,
    MulChar.sum_eq_zero_of_ne_one h1, MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr h1),
    Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

/-! ### Module 3: the triple sum -/

theorem p369_shift {F : Type*} [Field F] [Fintype F] (a b : MulChar F ℂ) {d : F} (hd : d ≠ 0) :
    ∑ x : F, a x * b (d - x) = (a * b) d * jacobiSum a b := by
  unfold jacobiSum
  rw [Finset.mul_sum]
  refine (Fintype.sum_bijective _ (mulLeft_bijective₀ d hd) _ _ fun x => ?_).symm
  rw [show d - d * x = d * (1 - x) by ring, map_mul, map_mul, MulChar.mul_apply]
  ring

theorem p369_J_vals {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1)
    (h1 : χ ≠ 1) :
    jacobiSum (1 : MulChar F ℂ) 1 = (Fintype.card F : ℂ) - 2 ∧
    jacobiSum 1 χ = -1 ∧ jacobiSum χ 1 = -1 ∧ jacobiSum 1 χ⁻¹ = -1 ∧ jacobiSum χ⁻¹ 1 = -1 ∧
    jacobiSum χ χ⁻¹ = -1 ∧ jacobiSum χ⁻¹ χ = -1 := by
  have h1' : χ⁻¹ ≠ 1 := inv_ne_one.mpr h1
  have e1 : jacobiSum χ χ⁻¹ = -1 := by
    rw [jacobiSum_nontrivial_inv h1, p369_neg_one χ h3]
  refine ⟨jacobiSum_one_one, jacobiSum_one_nontrivial h1, ?_, jacobiSum_one_nontrivial h1', ?_,
    e1, ?_⟩
  · rw [jacobiSum_comm]; exact jacobiSum_one_nontrivial h1
  · rw [jacobiSum_comm]; exact jacobiSum_one_nontrivial h1'
  · rw [jacobiSum_comm]; exact e1

/-- `Q(d) = ∑ y, E y * E (d - y)` for all `d`. -/
theorem p369_Q {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ)
    (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) (d : F) :
    ∑ y : F, p369_E χ y * p369_E χ (d - y) =
      (if d = 0 then 3 * ((Fintype.card F : ℂ) - 1) else 0) +
        ((Fintype.card F : ℂ) - 4) * (1 : MulChar F ℂ) d +
        (jacobiSum χ⁻¹ χ⁻¹ - 2) * χ d + (jacobiSum χ χ - 2) * χ⁻¹ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [if_pos rfl, MulChar.map_zero, MulChar.map_zero, MulChar.map_zero]
    have hE : ∀ y : F, p369_E χ y * p369_E χ (0 - y) = 3 * p369_E χ y := by
      intro y
      have hy : χ (0 - y) = χ y := by
        rw [zero_sub, show -y = (-1) * y by ring, map_mul, p369_neg_one χ h3, one_mul]
      rw [p369_E_eq χ h3, p369_E_eq χ h3, hy]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun y _ => hE y, ← Finset.mul_sum, p369_sum_E χ h1]
    ring
  · obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := p369_J_vals χ h3 h1
    rw [if_neg hd]
    unfold p369_E
    simp only [add_mul, mul_add, Finset.sum_add_distrib, p369_shift _ _ hd]
    rw [one_mul, one_mul, one_mul, mul_one, mul_one, mul_inv_cancel, inv_mul_cancel,
      p369_sq_eq_inv χ h3, p369_inv_sq_eq χ h3, j1, j2, j3, j4, j5, j6, j7,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hd)]
    ring

theorem p369_W {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ)
    (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1)
    (hJ : jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (Fintype.card F : ℂ)) :
    ∑ x : F, ∑ y : F, p369_E χ x * p369_E χ y * p369_E χ (1 - x - y) =
      (Fintype.card F : ℂ) ^ 2 + 3 * (Fintype.card F : ℂ) + 15 -
        4 * (jacobiSum χ χ + jacobiSum χ⁻¹ χ⁻¹) := by
  obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := p369_J_vals χ h3 h1
  have hin : ∀ x : F, ∑ y : F, p369_E χ x * p369_E χ y * p369_E χ (1 - x - y) =
      p369_E χ x * ((if 1 - x = 0 then 3 * ((Fintype.card F : ℂ) - 1) else 0) +
        ((Fintype.card F : ℂ) - 4) * (1 : MulChar F ℂ) (1 - x) +
        (jacobiSum χ⁻¹ χ⁻¹ - 2) * χ (1 - x) + (jacobiSum χ χ - 2) * χ⁻¹ (1 - x)) := by
    intro x
    rw [← p369_Q χ h3 h1 (1 - x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  have hS : ∀ ψ : MulChar F ℂ, ∑ x : F, p369_E χ x * ψ (1 - x) =
      jacobiSum 1 ψ + jacobiSum χ ψ + jacobiSum χ⁻¹ ψ := by
    intro ψ
    unfold p369_E jacobiSum
    simp only [add_mul, Finset.sum_add_distrib]
  have hI : ∑ x : F, p369_E χ x * (if 1 - x = 0 then 3 * ((Fintype.card F : ℂ) - 1) else 0) =
      3 * (3 * ((Fintype.card F : ℂ) - 1)) := by
    rw [Finset.sum_eq_single (1 : F)]
    · rw [sub_self, if_pos rfl, p369_E_eq χ h3, map_one, if_pos rfl]
    · intro x _ hx
      rw [if_neg (fun h => hx (sub_eq_zero.mp h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun x _ => hin x]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hI]
  have r1 : ∀ c : ℂ, ∀ ψ : MulChar F ℂ, ∑ x : F, p369_E χ x * (c * ψ (1 - x)) =
      c * (jacobiSum 1 ψ + jacobiSum χ ψ + jacobiSum χ⁻¹ ψ) := by
    intro c ψ
    rw [← hS ψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [r1, r1, r1, j1, j2, j3, j4, j5, j6, j7]
  linear_combination 2 * hJ

/-! ### Module 2: the Jacobi sum `J(χ,χ)` as an element of `ℤ[ω]` -/

theorem p369_adjoin {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ {ω}) : ∃ c d : ℤ, z = c + d * ω := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by rw [hx]; push_cast; ring⟩
  | algebraMap r => exact ⟨r, 0, by rw [eq_intCast (algebraMap ℤ ℂ) r]; push_cast; ring⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c, d, rfl⟩ := ihx
    obtain ⟨c', d', rfl⟩ := ihy
    exact ⟨c + c', d + d', by push_cast; ring⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨c, d, rfl⟩ := ihx
    obtain ⟨c', d', rfl⟩ := ihy
    exact ⟨c * c' - d * d', c * d' + c' * d - d * d', by
      push_cast; linear_combination ((d : ℂ) * d') * hω⟩

theorem p369_jacobi {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1)
    (h1 : χ ≠ 1) (hF : 3 ∣ Fintype.card F - 1) (hchar : ringChar ℂ ≠ ringChar F) :
    ∃ Lp e : ℤ, Lp ^ 2 + 27 * e ^ 2 = 4 * (Fintype.card F : ℤ) ∧ Lp % 3 = 1 ∧
      jacobiSum χ χ + jacobiSum χ⁻¹ χ⁻¹ = (Lp : ℂ) ∧
      jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (Fintype.card F : ℂ) := by
  obtain ⟨ω, hprim⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hω3 : ω ^ 3 = 1 := hprim.pow_eq_one
  have hωne : ω ≠ 1 := hprim.ne_one (by norm_num)
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h0 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact absurd (sub_eq_zero.mp h') hωne
    · exact h'
  have hstar : star ω = -1 - ω := by
    have hn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω3 (by norm_num)
    have hinv : ω⁻¹ = -1 - ω := inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℂ) * hω)
    rw [Complex.star_def, ← Complex.inv_eq_conj hn, hinv]
  have hJ' : jacobiSum χ⁻¹ χ⁻¹ = star (jacobiSum χ χ) := by
    rw [← MulChar.star_eq_inv]
    simp only [jacobiSum, star_sum, star_mul', MulChar.star_apply]
  have hprod : jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (Fintype.card F : ℂ) :=
    jacobiSum_mul_jacobiSum_inv hchar h1 h1 (by rw [p369_sq_eq_inv χ h3]; exact inv_ne_one.mpr h1)
  obtain ⟨z, hz, hJ⟩ := exists_jacobiSum_eq_neg_one_add (n := 3) (by norm_num) h3 h3 hF hprim
  obtain ⟨c, d, rfl⟩ := p369_adjoin hω hz
  have hJ2 : jacobiSum χ χ = ((3 * d - 1 : ℤ) : ℂ) + ((3 * (d - c) : ℤ) : ℂ) * ω := by
    push_cast
    linear_combination hJ + ((c : ℂ) + d * (ω - 3)) * hω
  have hJ3 : jacobiSum χ⁻¹ χ⁻¹ =
      ((3 * d - 1 : ℤ) : ℂ) + ((3 * (d - c) : ℤ) : ℂ) * (-1 - ω) := by
    rw [hJ', hJ2, star_add, star_mul', star_intCast, star_intCast, hstar]
  refine ⟨6 * d - 2 - 3 * (d - c), d - c, ?_, by omega, ?_, hprod⟩
  · have hc : (((3 * d - 1) ^ 2 - (3 * d - 1) * (3 * (d - c)) + (3 * (d - c)) ^ 2 : ℤ) : ℂ) =
        ((Fintype.card F : ℤ) : ℂ) := by
      push_cast
      rw [← hprod, hJ2, hJ3]
      push_cast
      linear_combination (3 * ((d : ℂ) - c)) ^ 2 * hω
    have hc' := Int.cast_injective hc
    linear_combination 4 * hc'
  · rw [hJ2, hJ3]
    push_cast
    ring

/-! ### Module 4: the count `N` of pairs `(x, y)` with `χ x = χ y = χ (1 - x - y) = 1` -/

/-- Number of `(x, y)` with `χ x = 1`, `χ y = 1`, `χ (1 - x - y) = 1`. -/
noncomputable def p369_N {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) : ℕ :=
  Nat.card {z : F × F // χ z.1 = 1 ∧ χ z.2 = 1 ∧ χ (1 - z.1 - z.2) = 1}

theorem p369_W_card {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1) :
    ∑ x : F, ∑ y : F, p369_E χ x * p369_E χ y * p369_E χ (1 - x - y) =
      27 * (p369_N χ : ℂ) := by
  classical
  have key : ∀ z : F × F, p369_E χ z.1 * p369_E χ z.2 * p369_E χ (1 - z.1 - z.2) =
      if (χ z.1 = 1 ∧ χ z.2 = 1 ∧ χ (1 - z.1 - z.2) = 1) then (27 : ℂ) else 0 := by
    intro z
    rw [p369_E_eq χ h3, p369_E_eq χ h3, p369_E_eq χ h3]
    by_cases a : χ z.1 = 1 <;> by_cases b : χ z.2 = 1 <;>
      by_cases c : χ (1 - z.1 - z.2) = 1 <;> norm_num [a, b, c]
  unfold p369_N
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc ∑ x : F, ∑ y : F, p369_E χ x * p369_E χ y * p369_E χ (1 - x - y)
      = ∑ z : F × F, p369_E χ z.1 * p369_E χ z.2 * p369_E χ (1 - z.1 - z.2) :=
        (Fintype.sum_prod_type' _).symm
    _ = ∑ z : F × F,
          if (χ z.1 = 1 ∧ χ z.2 = 1 ∧ χ (1 - z.1 - z.2) = 1) then (27 : ℂ) else 0 :=
        Finset.sum_congr rfl fun z _ => key z
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]

theorem p369_card_mod {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ)
    (h3ne : (3 : F) ≠ 0) : p369_N χ ≡ (if χ 3 = 1 then 1 else 0) [MOD 3] := by
  classical
  have hfact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold p369_N
  rw [Nat.card_eq_fintype_card]
  let f : Function.End {z : F × F // χ z.1 = 1 ∧ χ z.2 = 1 ∧ χ (1 - z.1 - z.2) = 1} :=
    fun z => ⟨(z.1.2, 1 - z.1.1 - z.1.2), z.2.2.1, z.2.2.2, by
      show χ (1 - z.1.2 - (1 - z.1.1 - z.1.2)) = 1
      rw [show (1 : F) - z.1.2 - (1 - z.1.1 - z.1.2) = z.1.1 by ring]
      exact z.2.1⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    funext z
    apply Subtype.ext
    apply Prod.ext
    · show 1 - z.1.2 - (1 - z.1.1 - z.1.2) = z.1.1
      ring
    · show 1 - (1 - z.1.1 - z.1.2) - (1 - z.1.2 - (1 - z.1.1 - z.1.2)) = z.1.2
      ring
  have hfix : ∀ z, f z = z → z.1 = ((3 : F)⁻¹, (3 : F)⁻¹) := by
    intro z hz
    have e1 : z.1.2 = z.1.1 := congrArg (fun w => w.1.1) hz
    have e2 : 1 - z.1.1 - z.1.2 = z.1.2 := congrArg (fun w => w.1.2) hz
    have e3 : 3 * z.1.1 = 1 := by linear_combination (-1 : F) * e2 - 2 * e1
    have e4 : z.1.1 = (3 : F)⁻¹ := eq_inv_of_mul_eq_one_right e3
    exact Prod.ext e4 (e1.trans e4)
  have hinv : χ (3 : F)⁻¹ = 1 → χ 3 = 1 := by
    intro h
    have hm : χ (3 : F)⁻¹ * χ 3 = 1 := by rw [← map_mul, inv_mul_cancel₀ h3ne, map_one]
    rw [h, one_mul] at hm
    exact hm
  have hcard := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
  refine hcard.trans ?_
  have key : ∀ inst : Fintype (Function.fixedPoints f),
      @Fintype.card (Function.fixedPoints f) inst = if χ 3 = 1 then 1 else 0 := by
    intro inst
    split_ifs with h
    · rw [Fintype.card_eq_one_iff]
      have h3i : χ (3 : F)⁻¹ = 1 := by
        have hm : χ (3 : F)⁻¹ * χ 3 = 1 := by rw [← map_mul, inv_mul_cancel₀ h3ne, map_one]
        rw [h, mul_one] at hm
        exact hm
      have hsum : (1 : F) - 3⁻¹ - 3⁻¹ = 3⁻¹ := by
        field_simp
        norm_num
      refine ⟨⟨⟨((3 : F)⁻¹, (3 : F)⁻¹), h3i, h3i, by rw [hsum]; exact h3i⟩, ?_⟩, ?_⟩
      · show f _ = _
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact hsum
      · intro y
        apply Subtype.ext
        apply Subtype.ext
        exact hfix y.1 y.2
    · rw [Fintype.card_eq_zero_iff]
      constructor
      intro y
      have hy := hfix y.1 y.2
      have hy1 : χ y.1.1.1 = 1 := y.1.2.1
      rw [hy] at hy1
      exact h (hinv hy1)
  rw [key]

/-! ### Module 5: arithmetic modulo 81 -/

theorem p369_arith (N p Lp e : ℤ) (h1 : 27 * N = p ^ 2 + 3 * p + 15 - 4 * Lp)
    (h2 : Lp ^ 2 + 27 * e ^ 2 = 4 * p) (h3 : Lp % 3 = 1) : N % 3 = 1 ↔ 3 ∣ e := by
  obtain ⟨k, rfl⟩ : ∃ k, Lp = 1 + 3 * k := ⟨Lp / 3, by omega⟩
  have key27 : 27 * (16 * N) = 27 * (7 - 4 * k + 6 * k ^ 2 + 4 * k ^ 3 + 3 * k ^ 4 + 14 * e ^ 2 +
      12 * (k * e ^ 2) + 18 * (k ^ 2 * e ^ 2) + 27 * e ^ 4) := by
    linear_combination 16 * h1 - (4 * p + (1 + 3 * k) ^ 2 + 27 * e ^ 2 + 12) * h2
  have key : 16 * N = 7 - 4 * k + 6 * k ^ 2 + 4 * k ^ 3 + 3 * k ^ 4 + 14 * e ^ 2 +
      12 * (k * e ^ 2) + 18 * (k ^ 2 * e ^ 2) + 27 * e ^ 4 := by
    linarith
  have hk : ∃ a, k ^ 3 = k + 3 * a := by
    obtain ⟨m, hm⟩ : ∃ m, k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 := ⟨k / 3, by omega⟩
    rcases hm with rfl | rfl | rfl
    · exact ⟨9 * m ^ 3 - m, by ring⟩
    · exact ⟨9 * m ^ 3 + 9 * m ^ 2 + 2 * m, by ring⟩
    · exact ⟨9 * m ^ 3 + 18 * m ^ 2 + 11 * m + 2, by ring⟩
  obtain ⟨a, ha⟩ := hk
  constructor
  · intro hN
    by_contra hne
    have he2 : ∃ t, e ^ 2 = 3 * t + 1 := by
      obtain ⟨m, hm⟩ : ∃ m, e = 3 * m + 1 ∨ e = 3 * m + 2 := ⟨e / 3, by omega⟩
      rcases hm with rfl | rfl
      · exact ⟨3 * m ^ 2 + 2 * m, by ring⟩
      · exact ⟨3 * m ^ 2 + 4 * m + 1, by ring⟩
    obtain ⟨t, ht⟩ := he2
    omega
  · rintro ⟨m, hm⟩
    have he2 : e ^ 2 = 3 * (3 * m ^ 2) := by rw [hm]; ring
    omega

/-! ### Module 6: `χ a = 1` forces `a` to be a cube -/

theorem p369_cube_of_chi {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h3 : χ ^ 3 = 1)
    (h1 : χ ≠ 1) {a : F} (ha : χ a = 1) : ∃ y : F, y ^ 3 = a := by
  have hfact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [MulChar.map_zero] at ha
    exact zero_ne_one ha
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hg1 : χ (g : F) ≠ 1 := by
    intro h
    apply h1
    rw [MulChar.eq_one_iff]
    intro u
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg u)
    rw [Units.val_pow_eq_pow_val, map_pow, h, one_pow]
  have hg3 : χ (g : F) ^ 3 = 1 := p369_val_cube χ h3 g.ne_zero
  have hord : orderOf (χ (g : F)) = 3 := orderOf_eq_prime hg3 hg1
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 a ha0))
  have hk1 : (g : F) ^ k = a := by
    have := congrArg (fun u : Fˣ => (u : F)) hk
    simpa using this
  have hk' : χ (g : F) ^ k = 1 := by rw [← map_pow, hk1, ha]
  have hdvd : 3 ∣ k := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr hk'
  obtain ⟨m, rfl⟩ := hdvd
  exact ⟨(g : F) ^ m, by rw [← pow_mul, mul_comm]; exact hk1⟩

/-! ### Module 7: uniqueness of the representation and the assembly -/

theorem p369_unique {p : ℕ} (hp : p.Prime) (L1 M1 L2 M2 : ℤ)
    (h1 : L1 ^ 2 + 27 * M1 ^ 2 = 4 * p) (h2 : L2 ^ 2 + 27 * M2 ^ 2 = 4 * p) :
    M1 ^ 2 = M2 ^ 2 := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have key : (L1 * M2 - L2 * M1) * (L1 * M2 + L2 * M1) = (p : ℤ) * (4 * (M2 ^ 2 - M1 ^ 2)) := by
    linear_combination M2 ^ 2 * h1 - M1 ^ 2 * h2
  have hsmall : ∀ A t : ℤ, A ^ 2 + 27 * ((p : ℤ) ^ 2 * t ^ 2) = 16 * (p : ℤ) ^ 2 → t = 0 := by
    intro A t h
    by_contra hne
    have ht2 : 1 ≤ t ^ 2 := by
      have := sq_pos_of_ne_zero hne
      omega
    have hmul := mul_le_mul_of_nonneg_left ht2 hp2.le
    linarith [sq_nonneg A]
  have hzero : (L1 * M2 - L2 * M1) * (L1 * M2 + L2 * M1) = 0 := by
    have hd : (p : ℤ) ∣ (L1 * M2 - L2 * M1) * (L1 * M2 + L2 * M1) := ⟨_, key⟩
    rcases hpp.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have e1 : (L1 * L2 + 27 * M1 * M2) ^ 2 + 27 * (L1 * M2 - L2 * M1) ^ 2 =
          16 * (p : ℤ) ^ 2 := by
        linear_combination (L2 ^ 2 + 27 * M2 ^ 2) * h1 + 4 * (p : ℤ) * h2
      rw [ht] at e1
      have ht0 := hsmall (L1 * L2 + 27 * M1 * M2) t (by linear_combination e1)
      rw [ht, ht0, mul_zero, zero_mul]
    · have e1 : (L1 * L2 - 27 * M1 * M2) ^ 2 + 27 * (L1 * M2 + L2 * M1) ^ 2 =
          16 * (p : ℤ) ^ 2 := by
        linear_combination (L2 ^ 2 + 27 * M2 ^ 2) * h1 + 4 * (p : ℤ) * h2
      rw [ht] at e1
      have ht0 := hsmall (L1 * L2 - 27 * M1 * M2) t (by linear_combination e1)
      rw [ht, ht0, mul_zero, mul_zero]
  rw [hzero] at key
  rcases mul_eq_zero.mp key.symm with h | h
  · exact absurd h hp0.ne'
  · linarith

theorem p369_final {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (L M : ℕ)
    (hLM : L ^ 2 + 27 * M ^ 2 = 4 * p) : (∃ x : ℕ, x ^ 3 ≡ 3 [MOD p]) ↔ 3 ∣ M := by
  have hfactp : Fact p.Prime := ⟨hp⟩
  have hcardF : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨ω, hprim⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hdvd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [hcardF]; omega
  obtain ⟨χ, hord⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hdvd hprim
  have h3 : χ ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one χ
  have h1 : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]
    exact hp.ne_zero.symm
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by norm_num) h'
    have h2 := hp.two_le
    interval_cases p <;> omega
  obtain ⟨Lp, e, hrep, hLp3, hsum, hprod⟩ := p369_jacobi χ h3 h1 hdvd hchar
  rw [hcardF] at hrep
  have hW := p369_W χ h3 h1 hprod
  rw [p369_W_card χ h3, hsum, hcardF] at hW
  have hWint : 27 * (p369_N χ : ℤ) = (p : ℤ) ^ 2 + 3 * p + 15 - 4 * Lp := by exact_mod_cast hW
  have hmod := p369_card_mod χ h3ne
  have harith := p369_arith (p369_N χ : ℤ) p Lp e hWint hrep hLp3
  have hχ3 : χ 3 = 1 ↔ (3 : ℤ) ∣ e := by
    constructor
    · intro h
      rw [if_pos h] at hmod
      apply harith.mp
      unfold Nat.ModEq at hmod
      omega
    · intro h
      by_contra hne
      rw [if_neg hne] at hmod
      have h4 := harith.mpr h
      unfold Nat.ModEq at hmod
      omega
  have hM : (M : ℤ) ^ 2 = e ^ 2 := p369_unique hp L M Lp e (by exact_mod_cast hLM) hrep
  have hMe : 3 ∣ M ↔ (3 : ℤ) ∣ e := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hM with h | h <;> omega
  rw [hMe, ← hχ3]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (x : ZMod p) ^ 3 = 3 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
      push_cast at this
      exact this
    have hx0 : (x : ZMod p) ≠ 0 := by
      intro h0
      rw [h0] at hx'
      exact h3ne (by rw [← hx']; ring)
    rw [← hx', map_pow]
    exact p369_val_cube χ h3 hx0
  · intro h
    obtain ⟨y, hy⟩ := p369_cube_of_chi χ h3 h1 h
    refine ⟨y.val, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hy

end Mo469941Corrected

open OMA.S_mo_469941 Mo469941Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp hp3 L M hLM
  exact p369_final hp hp3 L M hLM
