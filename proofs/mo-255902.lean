import OMAStatements.S_mo_255902

import Mathlib

/-!
# MathOverflow 255902: SL₂(ℤ/ℓ^k ℤ) is perfect for every prime ℓ > 3

In a commutative ring where 2 and 3 are invertible every elementary matrix is a commutator with diag(2, 1/2); in
ℤ/ℓ^k ℤ one of the entries of the first column of a matrix of determinant 1 is a unit, so the elementary matrices
generate SL₂.
-/

namespace MO255902Corrected
open OMA.S_mo_255902

section P75
open scoped commutatorElement
variable {R : Type*} [CommRing R]

def p75U (x : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two_of]⟩

def p75L (x : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two_of]⟩

def p75D (a b : R) (h : a * b = 1) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![a, 0; 0, b], by simp [Matrix.det_fin_two_of, h]⟩

def p75W (a b : R) (h : a * b = 1) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, a; -b, 0], by simp [Matrix.det_fin_two_of, h]⟩

theorem p75_comm_eq {G : Type*} [Group G] (a b c : G) (h : a * b = c * b * a) :
    ⁅a, b⁆ = c := by
  rw [commutatorElement_def, h]; group

theorem p75_U3 (h : R) (h2 : 2 * h = 1) (y : R) :
    p75U (3 * y) ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  have e : p75D 2 h h2 * p75U y = p75U (3 * y) * p75U y * p75D 2 h h2 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [p75D, p75U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (-2 * y) * h2 | linear_combination (2 * y) * h2
  rw [← p75_comm_eq _ _ _ e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem p75_L3 (h : R) (h2 : 2 * h = 1) (y : R) :
    p75L (3 * y) ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  have h2' : h * 2 = 1 := by rw [mul_comm]; exact h2
  have e : p75D h 2 h2' * p75L y = p75L (3 * y) * p75L y * p75D h 2 h2' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [p75D, p75L, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (-2 * y) * h2 | linear_combination (2 * y) * h2
  rw [← p75_comm_eq _ _ _ e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem p75_Umem (h t : R) (h2 : 2 * h = 1) (h3 : 3 * t = 1) (x : R) :
    p75U x ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  have e : x = 3 * (t * x) := by linear_combination (-x) * h3
  rw [e]; exact p75_U3 h h2 _

theorem p75_Lmem (h t : R) (h2 : 2 * h = 1) (h3 : 3 * t = 1) (x : R) :
    p75L x ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  have e : x = 3 * (t * x) := by linear_combination (-x) * h3
  rw [e]; exact p75_L3 h h2 _

theorem p75_W_eq (a b : R) (hab : a * b = 1) :
    p75W a b hab = p75U a * p75L (-b) * p75U a := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [p75W, p75L, p75U, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (first | ring1 | linear_combination hab | linear_combination -hab | linear_combination (1 - a) * hab | linear_combination (a - 1) * hab | linear_combination a * hab | linear_combination (-a) * hab | linear_combination b * hab | linear_combination (-b) * hab)

theorem p75_D_eq (a b : R) (hab : a * b = 1) :
    p75D a b hab = p75W a b hab * p75W (-1) (-1) (by ring) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [p75W, p75D, Matrix.mul_apply, Fin.sum_univ_two]

theorem p75_Dmem (h t : R) (h2 : 2 * h = 1) (h3 : 3 * t = 1) (a b : R) (hab : a * b = 1) :
    p75D a b hab ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  have hm : ∀ (c d : R) (hcd : c * d = 1),
      p75W c d hcd ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
    intro c d hcd
    rw [p75_W_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (p75_Umem h t h2 h3 _) (p75_Lmem h t h2 h3 _))
      (p75_Umem h t h2 h3 _)
  rw [p75_D_eq]
  exact Subgroup.mul_mem _ (hm _ _ _) (hm _ _ _)

theorem p75_unit_mem (h t : R) (h2 : 2 * h = 1) (h3 : 3 * t = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (ai : R) (hai : g 0 0 * ai = 1) :
    g ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  have e : g = p75L (g 1 0 * ai) * p75D (g 0 0) ai hai * p75U (ai * g 0 1) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [p75D, p75L, p75U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (first | ring1 | linear_combination (-(g 0 1)) * hai | linear_combination (g 0 1) * hai | linear_combination (-(g 1 0)) * hai | linear_combination (g 1 0) * hai | linear_combination (-(g 1 0 * ai * g 0 1 + g 1 1)) * hai + ai * hdet | linear_combination (g 1 0 * ai * g 0 1 + g 1 1) * hai - ai * hdet)
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (p75_Lmem h t h2 h3 _) (p75_Dmem h t h2 h3 _ _ _))
    (p75_Umem h t h2 h3 _)

theorem p75_mem_of_unit (h t : R) (h2 : 2 * h = 1) (h3 : 3 * t = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) R)
    (hg : (∃ ai, g 0 0 * ai = 1) ∨ ∃ ci, g 1 0 * ci = 1) :
    g ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) R) := by
  rcases hg with ⟨ai, hai⟩ | ⟨ci, hci⟩
  · exact p75_unit_mem h t h2 h3 g ai hai
  · rw [← Subgroup.mul_mem_cancel_left _ (p75_Umem h t h2 h3 ((1 - g 0 0) * ci))]
    apply p75_unit_mem h t h2 h3 _ 1
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    simp [p75U, Matrix.mul_apply, Fin.sum_univ_two]
    first | linear_combination (1 - g 0 0) * hci | linear_combination (g 0 0 - 1) * hci

end P75

theorem p75_nonunit (l k : ℕ) (hl : l.Prime) (x : ZMod (l ^ k)) (hx : ¬ IsUnit x) :
    ∃ y : ZMod (l ^ k), x = (l : ZMod (l ^ k)) * y := by
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hv : ¬ Nat.Coprime x.val (l ^ k) := by
    intro hc; apply hx
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime _ _).2 hc
  have hd : l ∣ x.val := by
    by_contra hnd
    exact hv (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hnd).symm)
  obtain ⟨m, hm⟩ := hd
  refine ⟨(m : ZMod (l ^ k)), ?_⟩
  calc x = ((x.val : ℕ) : ZMod (l ^ k)) := (ZMod.natCast_zmod_val x).symm
    _ = (l : ZMod (l ^ k)) * m := by rw [hm]; push_cast; ring

theorem p75_l_not_unit (l k : ℕ) (hl : l.Prime) (hk : 1 ≤ k) :
    ¬ IsUnit (l : ZMod (l ^ k)) := by
  intro hu
  have hc := (ZMod.isUnit_iff_coprime l (l ^ k)).1 hu
  have h1 := Nat.Coprime.eq_one_of_dvd hc (dvd_pow_self l (by omega))
  exact hl.one_lt.ne' h1

end MO255902Corrected

open OMA.S_mo_255902 MO255902Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_255902.main := by
  intro l k hl hl3 hk
  have u2 : IsUnit ((2 : ℕ) : ZMod (l ^ k)) := (ZMod.isUnit_iff_coprime 2 (l ^ k)).2
    (Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_two hl).2 (by omega)))
  have u3 : IsUnit ((3 : ℕ) : ZMod (l ^ k)) := (ZMod.isUnit_iff_coprime 3 (l ^ k)).2
    (Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_three hl).2 (by omega)))
  obtain ⟨h, hh⟩ := u2.exists_right_inv
  obtain ⟨t, ht⟩ := u3.exists_right_inv
  push_cast at hh ht
  rw [Subgroup.eq_top_iff']
  intro g
  apply p75_mem_of_unit h t hh ht g
  by_contra hne
  have na : ¬ IsUnit (g 0 0) := fun hu => by
    obtain ⟨ai, hai⟩ := hu.exists_right_inv
    exact hne (Or.inl ⟨ai, hai⟩)
  have nc : ¬ IsUnit (g 1 0) := fun hu => by
    obtain ⟨ci, hci⟩ := hu.exists_right_inv
    exact hne (Or.inr ⟨ci, hci⟩)
  obtain ⟨y1, hy1⟩ := p75_nonunit l k hl _ na
  obtain ⟨y2, hy2⟩ := p75_nonunit l k hl _ nc
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact this
  have e : (l : ZMod (l ^ k)) * (y1 * g 1 1 - g 0 1 * y2) = 1 := by
    linear_combination hdet - g 1 1 * hy1 + g 0 1 * hy2
  exact p75_l_not_unit l k hl hk (IsUnit.of_mul_eq_one _ e)
