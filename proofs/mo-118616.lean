import OMAStatements.S_mo_118616

import Mathlib

/-!
# MathOverflow 118616 for arbitrary groups: square-summable right differences, but not left ones

G is the infinite dihedral group `DihedralGroup 0` with elements r i and sr i (i an integer), and f(r i) = 1 for
i > 0, f(sr i) = 1 for i < 0, f = 0 otherwise. Multiplying on the right by r j or sr j changes the index by at most
|j| and keeps the type of f's rule, so f(x·g) = f(x) unless the index of x lies between −|j| and |j|: every right
difference has finite support and is square-summable. Multiplying on the left by the reflection sr 0 (its own
inverse) exchanges r i and sr i, so at x = r (n+1) the left difference is 0 − 1 for every natural n: infinitely
many terms of norm 1, not summable. The group is lifted to the universe of the statement by `ULift`.
-/

namespace Mo118616Changed
open OMA.S_mo_118616

-- Witness: the infinite dihedral group DihedralGroup 0 (ZMod 0 is the integers by definition),
-- f (r i) = 1 if 0 < i, f (sr i) = 1 if i < 0, and 0 otherwise.
noncomputable def p264A (i : ℤ) : ℂ := if 0 < i then 1 else 0

noncomputable def p264B (i : ℤ) : ℂ := if i < 0 then 1 else 0

noncomputable def p264F : _root_.DihedralGroup 0 → ℂ
  | _root_.DihedralGroup.r i => p264A i
  | _root_.DihedralGroup.sr i => p264B i

theorem p264_cases (x : _root_.DihedralGroup 0) :
    ∃ i : ℤ, x = _root_.DihedralGroup.r i ∨ x = _root_.DihedralGroup.sr i := by
  cases x with
  | r i => exact ⟨i, Or.inl rfl⟩
  | sr i => exact ⟨i, Or.inr rfl⟩

theorem p264_r (i : ℤ) : p264F (_root_.DihedralGroup.r i) = p264A i := rfl

theorem p264_s (i : ℤ) : p264F (_root_.DihedralGroup.sr i) = p264B i := rfl

theorem p264_rr (i j : ℤ) :
    p264F (_root_.DihedralGroup.r i * _root_.DihedralGroup.r j) = p264A (i + j) := rfl

theorem p264_rs (i j : ℤ) :
    p264F (_root_.DihedralGroup.r i * _root_.DihedralGroup.sr j) = p264B (j - i) := rfl

theorem p264_sr (i j : ℤ) :
    p264F (_root_.DihedralGroup.sr i * _root_.DihedralGroup.r j) = p264B (i + j) := rfl

theorem p264_ss (i j : ℤ) :
    p264F (_root_.DihedralGroup.sr i * _root_.DihedralGroup.sr j) = p264A (j - i) := rfl

theorem p264_inv (i : ℤ) :
    (_root_.DihedralGroup.sr i : _root_.DihedralGroup 0)⁻¹ = _root_.DihedralGroup.sr i := rfl

-- Right translation by an element of index j changes f only at elements of index i between
-- -|j| and |j|.
theorem p264_key (x g : _root_.DihedralGroup 0) (i j : ℤ)
    (hx : x = _root_.DihedralGroup.r i ∨ x = _root_.DihedralGroup.sr i)
    (hg : g = _root_.DihedralGroup.r j ∨ g = _root_.DihedralGroup.sr j)
    (h : ¬ ((-j ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ -j))) : p264F (x * g) = p264F x := by
  rcases hx with rfl | rfl <;> rcases hg with rfl | rfl
  · rw [p264_rr, p264_r]
    unfold p264A
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [p264_rs, p264_r]
    unfold p264A p264B
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [p264_sr, p264_s]
    unfold p264B
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [p264_ss, p264_s]
    unfold p264A p264B
    split_ifs <;> first | rfl | (exfalso; omega)

-- Every right difference is finitely supported, hence square summable.
theorem p264_right (g : _root_.DihedralGroup 0) :
    Summable fun x : _root_.DihedralGroup 0 => ‖p264F (x * g) - p264F x‖ ^ 2 := by
  obtain ⟨j, hg⟩ := p264_cases g
  apply summable_of_ne_finset_zero
    (s := (Finset.Icc (-j) j ∪ Finset.Icc j (-j)).image
        (fun i : ℤ => (_root_.DihedralGroup.r i : _root_.DihedralGroup 0)) ∪
      (Finset.Icc (-j) j ∪ Finset.Icc j (-j)).image
        (fun i : ℤ => (_root_.DihedralGroup.sr i : _root_.DihedralGroup 0)))
  intro x hx
  obtain ⟨i, hi⟩ := p264_cases x
  have hnot : ¬ ((-j ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ -j)) := by
    intro hij
    apply hx
    have hmem : i ∈ Finset.Icc (-j) j ∪ Finset.Icc j (-j) := by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      exact hij
    rcases hi with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hmem, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hmem, rfl⟩)
  rw [p264_key x g i j hi hg hnot, sub_self, norm_zero]
  exact zero_pow two_ne_zero

-- The left difference at the reflection sr 0 has norm 1 at every r (n + 1).
theorem p264_left :
    ¬ Summable fun x : _root_.DihedralGroup 0 =>
      ‖p264F ((_root_.DihedralGroup.sr (0 : ℤ) : _root_.DihedralGroup 0)⁻¹ * x) -
        p264F x‖ ^ 2 := by
  intro h
  have hinj : Function.Injective
      (fun n : ℕ => (_root_.DihedralGroup.r ((n : ℤ) + 1 : ℤ) : _root_.DihedralGroup 0)) := by
    intro a b hab
    have h2 : (a : ℤ) + 1 = (b : ℤ) + 1 := _root_.DihedralGroup.r.inj hab
    omega
  have h1 := h.comp_injective hinj
  have h3 : ((fun x : _root_.DihedralGroup 0 =>
      ‖p264F ((_root_.DihedralGroup.sr (0 : ℤ) : _root_.DihedralGroup 0)⁻¹ * x) -
        p264F x‖ ^ 2) ∘
      fun n : ℕ => (_root_.DihedralGroup.r ((n : ℤ) + 1 : ℤ) : _root_.DihedralGroup 0)) =
      fun _ : ℕ => (1 : ℝ) := by
    funext n
    show ‖p264F ((_root_.DihedralGroup.sr (0 : ℤ) : _root_.DihedralGroup 0)⁻¹ *
      _root_.DihedralGroup.r ((n : ℤ) + 1 : ℤ)) -
      p264F (_root_.DihedralGroup.r ((n : ℤ) + 1 : ℤ))‖ ^ 2 = 1
    rw [p264_inv, p264_sr, p264_r]
    unfold p264A p264B
    rw [if_neg (by omega), if_pos (by omega), zero_sub, norm_neg, norm_one, one_pow]
  rw [h3] at h1
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h1)

end Mo118616Changed

open OMA.S_mo_118616 Mo118616Changed in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118616.main) := by
  intro h
  have h1 := h (_root_.ULift (_root_.DihedralGroup 0)) (fun x => p264F x.down)
    (fun g => (Equiv.summable_iff Equiv.ulift
      (f := fun y : _root_.DihedralGroup 0 => ‖p264F (y * g.down) - p264F y‖ ^ 2)).mpr
      (p264_right g.down))
    (_root_.ULift.up (_root_.DihedralGroup.sr (0 : ℤ)))
  exact p264_left ((Equiv.summable_iff Equiv.ulift
    (f := fun y : _root_.DihedralGroup 0 =>
      ‖p264F ((_root_.DihedralGroup.sr (0 : ℤ) : _root_.DihedralGroup 0)⁻¹ * y) -
        p264F y‖ ^ 2)).mp h1)
