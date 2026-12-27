import OMAStatements.S_mo_319337

import Mathlib

/-!
# Affine subspaces of orthogonal matrices over F_2: a lower bound for every n

Lower bound (construction from a comment by ckpxgfnksd-max in issue 243863): let m = n / 2 and let P be the
n by m matrix with columns e1+e2, e3+e4, ...; then Pᵗ P = 0, so for every symmetric C the matrix 1 + P C Pᵗ
is orthogonal, and C ↦ P C Pᵗ is injective (a left inverse Q of P). Symmetric matrices are indexed by
Sym2 (Fin m), which has C(m + 1, 2) elements.
n = 4, upper bound 3: after translating by one member, map the direction space to F_2² by two matrix
entries; the kernel has at most two elements by a finite check on the eight orthogonal matrices with these
entries prescribed. Hence the dimension is at most 2 + 1.
-/

namespace Mo319337Corrected
open OMA.S_mo_319337

-- MODULE 1: the finite key lemma for n = 4
def p451_M : Fin 8 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0],
    !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![1, 0, 1, 1; 1, 1, 0, 1; 0, 1, 1, 1; 1, 1, 1, 0],
    !![1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0; 0, 1, 1, 1],
    !![1, 1, 1, 0; 1, 1, 0, 1; 0, 1, 1, 1; 1, 0, 1, 1],
    !![1, 1, 1, 0; 1, 1, 0, 1; 1, 0, 1, 1; 0, 1, 1, 1]]

def p451_TA : Fin 6 → Fin 2 → Fin 4 → ZMod 2 :=
  ![![![1, 0, 0, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![1, 0, 1, 1], ![0, 1, 0, 0]],
    ![![1, 0, 1, 1], ![1, 1, 0, 1]],
    ![![1, 1, 1, 0], ![0, 0, 0, 1]],
    ![![1, 1, 1, 0], ![1, 1, 0, 1]]]

theorem p451_stA : ∀ b00 b01 b02 b03 : ZMod 2, b00 = 1 → b00 * b00 + b01 * b01 + b02 * b02 + b03 * b03 = 1 →
    ∀ b10 b11 b12 b13 : ZMod 2, b12 = 0 → b10 * b10 + b11 * b11 + b12 * b12 + b13 * b13 = 1 →
    b00 * b10 + b01 * b11 + b02 * b12 + b03 * b13 = 0 →
    ∃ p : Fin 6, ![b00, b01, b02, b03] = p451_TA p 0 ∧ ![b10, b11, b12, b13] = p451_TA p 1 := by
  decide +kernel

theorem p451_stB : ∀ p : Fin 6, ∀ b20 b21 b22 b23 : ZMod 2,
    b20 * b20 + b21 * b21 + b22 * b22 + b23 * b23 = 1 →
    p451_TA p 0 0 * b20 + p451_TA p 0 1 * b21 + p451_TA p 0 2 * b22 + p451_TA p 0 3 * b23 = 0 →
    p451_TA p 1 0 * b20 + p451_TA p 1 1 * b21 + p451_TA p 1 2 * b22 + p451_TA p 1 3 * b23 = 0 →
    ∀ b30 b31 b32 b33 : ZMod 2,
    b30 * b30 + b31 * b31 + b32 * b32 + b33 * b33 = 1 →
    p451_TA p 0 0 * b30 + p451_TA p 0 1 * b31 + p451_TA p 0 2 * b32 + p451_TA p 0 3 * b33 = 0 →
    p451_TA p 1 0 * b30 + p451_TA p 1 1 * b31 + p451_TA p 1 2 * b32 + p451_TA p 1 3 * b33 = 0 →
    b20 * b30 + b21 * b31 + b22 * b32 + b23 * b33 = 0 →
    ∃ q : Fin 8, Matrix.of ![p451_TA p 0, p451_TA p 1, ![b20, b21, b22, b23], ![b30, b31, b32, b33]] = p451_M q := by
  decide +kernel

theorem p451_dot (B : Matrix (Fin 4) (Fin 4) (ZMod 2)) (H : B * B.transpose = 1) (i j : Fin 4) :
    B i 0 * B j 0 + B i 1 * B j 1 + B i 2 * B j 2 + B i 3 * B j 3 = if i = j then 1 else 0 := by
  have h := congrFun (congrFun H i) j
  rw [Matrix.mul_apply, Fin.sum_univ_four] at h
  simp only [Matrix.transpose_apply, Matrix.one_apply] at h
  exact h

theorem p451_ext4 (A B : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (h : A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 0 3 = B 0 3 ∧
      A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧ A 1 3 = B 1 3 ∧
      A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 ∧ A 2 3 = B 2 3 ∧
      A 3 0 = B 3 0 ∧ A 3 1 = B 3 1 ∧ A 3 2 = B 3 2 ∧ A 3 3 = B 3 3) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem p451_list (B : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h1 : B * B.transpose = 1)
    (a1 : B 0 0 = 1) (a2 : B 1 2 = 0) : ∃ p : Fin 8, B = p451_M p := by
  obtain ⟨p, hp⟩ := p451_stA (B 0 0) (B 0 1) (B 0 2) (B 0 3) a1 (p451_dot B h1 0 0)
    (B 1 0) (B 1 1) (B 1 2) (B 1 3) a2 (p451_dot B h1 1 1) (p451_dot B h1 0 1)
  have key := p451_stB p
  simp only [← hp.1, ← hp.2] at key
  obtain ⟨q, hq⟩ := key (B 2 0) (B 2 1) (B 2 2) (B 2 3) (p451_dot B h1 2 2) (p451_dot B h1 0 2) (p451_dot B h1 1 2)
    (B 3 0) (B 3 1) (B 3 2) (B 3 3) (p451_dot B h1 3 3) (p451_dot B h1 0 3) (p451_dot B h1 1 3) (p451_dot B h1 2 3)
  refine ⟨q, ?_⟩
  rw [← hq]
  exact p451_ext4 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem p451_pairs : ∀ p q : Fin 8,
    (p451_M p + p451_M q + 1) * (p451_M p + p451_M q + 1).transpose = 1 → p = 0 ∨ q = 0 ∨ p = q := by
  decide +kernel

theorem p451_M0 : p451_M 0 = 1 := by
  decide +kernel

theorem p451_key (B1 B2 : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h1 : B1 * B1.transpose = 1)
    (h2 : B2 * B2.transpose = 1) (h3 : (B1 + B2 + 1) * (B1 + B2 + 1).transpose = 1)
    (a1 : B1 0 0 = 1) (a2 : B1 1 2 = 0) (a3 : B2 0 0 = 1) (a4 : B2 1 2 = 0) :
    B1 = 1 ∨ B2 = 1 ∨ B1 = B2 := by
  obtain ⟨p, rfl⟩ := p451_list B1 h1 a1 a2
  obtain ⟨q, rfl⟩ := p451_list B2 h2 a3 a4
  rcases p451_pairs p q h3 with h | h | h
  · left
    rw [h, p451_M0]
  · right
    left
    rw [h, p451_M0]
  · right
    right
    rw [h]

-- MODULE 2: the upper bound 3 for n = 4
theorem p451_trans (A0 d : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h0 : A0 * A0.transpose = 1)
    (h1 : (A0 + d) * (A0 + d).transpose = 1) :
    (1 + A0.transpose * d) * (1 + A0.transpose * d).transpose = 1 := by
  have h0' : A0.transpose * A0 = 1 := mul_eq_one_comm.mp h0
  have e : 1 + A0.transpose * d = A0.transpose * (A0 + d) := by rw [Matrix.mul_add, h0']
  rw [e, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (A0 + d), h1,
    Matrix.one_mul, h0']

def p451_phi (A0 : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    Matrix (Fin 4) (Fin 4) (ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun d := ![(A0.transpose * d) 0 0, (A0.transpose * d) 1 2]
  map_add' x y := by
    rw [Matrix.mul_add]
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    rw [Matrix.mul_smul]
    ext i
    fin_cases i <;> rfl

theorem p451_char2 (X Y : Matrix (Fin 4) (Fin 4) (ZMod 2)) : (1 + X) + (1 + Y) + 1 = 1 + (X + Y) := by
  have h : (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) + 1 = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  calc (1 + X) + (1 + Y) + 1 = (1 + 1) + (1 + (X + Y)) := by abel
    _ = 1 + (X + Y) := by rw [h, zero_add]

theorem p451_upper (W : AffineSubspace (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (hne : (W : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))).Nonempty)
    (hW : ∀ A ∈ W, A * A.transpose = 1) : Module.finrank (ZMod 2) W.direction ≤ 3 := by
  obtain ⟨A0, hA0⟩ := hne
  have h0 := hW A0 hA0
  have horth : ∀ d ∈ W.direction, (1 + A0.transpose * d) * (1 + A0.transpose * d).transpose = 1 := by
    intro d hd
    have h := hW (d + A0) (AffineSubspace.vadd_mem_of_mem_direction hd hA0)
    rw [add_comm] at h
    exact p451_trans A0 d h0 h
  have hinj : ∀ d : Matrix (Fin 4) (Fin 4) (ZMod 2), A0.transpose * d = 0 → d = 0 := by
    intro d hd
    have h : A0 * (A0.transpose * d) = d := by rw [← Matrix.mul_assoc, h0, Matrix.one_mul]
    rw [← h, hd, Matrix.mul_zero]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker ((p451_phi A0).comp W.direction.subtype)) ≤ 1 := by
    by_cases hz : ∀ w : LinearMap.ker ((p451_phi A0).comp W.direction.subtype), w = 0
    · exact finrank_le_one 0 (fun w => ⟨0, by rw [hz w, smul_zero]⟩)
    · rw [not_forall] at hz
      obtain ⟨v, hv⟩ := hz
      refine finrank_le_one v (fun w => ?_)
      have hv0 : (A0.transpose * ((v : W.direction) : Matrix (Fin 4) (Fin 4) (ZMod 2))) 0 0 = 0 :=
        congrFun (LinearMap.mem_ker.mp v.2) 0
      have hv1 : (A0.transpose * ((v : W.direction) : Matrix (Fin 4) (Fin 4) (ZMod 2))) 1 2 = 0 :=
        congrFun (LinearMap.mem_ker.mp v.2) 1
      have hw0 : (A0.transpose * ((w : W.direction) : Matrix (Fin 4) (Fin 4) (ZMod 2))) 0 0 = 0 :=
        congrFun (LinearMap.mem_ker.mp w.2) 0
      have hw1 : (A0.transpose * ((w : W.direction) : Matrix (Fin 4) (Fin 4) (ZMod 2))) 1 2 = 0 :=
        congrFun (LinearMap.mem_ker.mp w.2) 1
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      have h3 := horth _ (W.direction.add_mem (w : W.direction).2 (v : W.direction).2)
      rw [Matrix.mul_add, ← p451_char2] at h3
      rcases p451_key _ _ (horth _ (w : W.direction).2) (horth _ (v : W.direction).2) h3
        (by rw [Matrix.add_apply, Matrix.one_apply_eq, hw0, add_zero])
        (by rw [Matrix.add_apply, Matrix.one_apply_ne h12, hw1, add_zero])
        (by rw [Matrix.add_apply, Matrix.one_apply_eq, hv0, add_zero])
        (by rw [Matrix.add_apply, Matrix.one_apply_ne h12, hv1, add_zero]) with h | h | h
      · refine ⟨0, ?_⟩
        rw [zero_smul]
        exact (Subtype.ext (Subtype.ext (hinj _ (add_eq_left.mp h)))).symm
      · exact absurd (Subtype.ext (Subtype.ext (hinj _ (add_eq_left.mp h)))) hv
      · refine ⟨1, ?_⟩
        rw [one_smul]
        have h' := add_left_cancel h
        have h'' : A0.transpose * (((w : W.direction) : Matrix (Fin 4) (Fin 4) (ZMod 2)) -
            ((v : W.direction) : Matrix (Fin 4) (Fin 4) (ZMod 2))) = 0 := by
          rw [Matrix.mul_sub, h', sub_self]
        exact (Subtype.ext (Subtype.ext (sub_eq_zero.mp (hinj _ h'')))).symm
  have hr := LinearMap.finrank_range_add_finrank_ker ((p451_phi A0).comp W.direction.subtype)
  have hrange := Submodule.finrank_le (LinearMap.range ((p451_phi A0).comp W.direction.subtype))
  rw [Module.finrank_fin_fun] at hrange
  omega

-- MODULE 3: the lower bound for every n (construction 1 + P C Pᵀ)
def p451_P (n : ℕ) : Matrix (Fin n) (Fin (n / 2)) (ZMod 2) :=
  Matrix.of fun i j => if i.val / 2 = j.val then 1 else 0

def p451_Q (n : ℕ) : Matrix (Fin (n / 2)) (Fin n) (ZMod 2) :=
  Matrix.of fun j i => if i.val = 2 * j.val then 1 else 0

def p451_sig (n : ℕ) (i : Fin n) : Fin n :=
  if h : i.val / 2 < n / 2 then ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩ else i

theorem p451_sig_val (n : ℕ) (i : Fin n) :
    (p451_sig n i).val = if i.val / 2 < n / 2 then 2 * (i.val / 2) + (1 - i.val % 2) else i.val := by
  unfold p451_sig
  split_ifs <;> rfl

theorem p451_sig_div (n : ℕ) (i : Fin n) : (p451_sig n i).val / 2 = i.val / 2 := by
  rw [p451_sig_val]
  split_ifs <;> omega

theorem p451_PtP (n : ℕ) : (p451_P n).transpose * p451_P n = 0 := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_ninvolution (p451_sig n) ?_ ?_ ?_ ?_
  · intro a
    simp only [Matrix.transpose_apply, p451_P, Matrix.of_apply, p451_sig_div]
    exact CharTwo.add_self_eq_zero _
  · intro a ha hfix
    apply ha
    have hv := congrArg Fin.val hfix
    rw [p451_sig_val] at hv
    have hj := j.2
    have hne : ¬ (a.val / 2 = j.val) := by
      intro h
      rw [if_pos (by omega)] at hv
      omega
    simp only [Matrix.transpose_apply, p451_P, Matrix.of_apply, if_neg hne, zero_mul]
  · intro a
    exact Finset.mem_univ _
  · intro a
    apply Fin.ext
    have h1 := p451_sig_val n (p451_sig n a)
    have h2 := p451_sig_val n a
    have h3 := p451_sig_div n a
    rw [h3] at h1
    rw [h1]
    split_ifs at h2 ⊢ <;> omega

theorem p451_QP (n : ℕ) : p451_Q n * p451_P n = 1 := by
  ext j j'
  rw [Matrix.mul_apply]
  have hlt : 2 * j.val < n := by
    have := j.2
    omega
  rw [Finset.sum_eq_single (⟨2 * j.val, hlt⟩ : Fin n)]
  · have h : (2 * j.val / 2 = j'.val) ↔ j = j' := by
      rw [Fin.ext_iff]
      omega
    simp only [p451_Q, p451_P, Matrix.of_apply, Matrix.one_apply, if_true, one_mul, h]
  · intro b _ hb
    have : ¬ (b.val = 2 * j.val) := fun h => hb (Fin.ext h)
    simp only [p451_Q, Matrix.of_apply, if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

def p451_C (m : ℕ) (c : Sym2 (Fin m) → ZMod 2) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => c s(i, j)

theorem p451_Ct (m : ℕ) (c : Sym2 (Fin m) → ZMod 2) : (p451_C m c).transpose = p451_C m c := by
  ext i j
  show c s(j, i) = c s(i, j)
  rw [Sym2.eq_swap]

def p451_L (n : ℕ) : (Sym2 (Fin (n / 2)) → ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun c := p451_P n * p451_C (n / 2) c * (p451_P n).transpose
  map_add' c c' := by
    have h : p451_C (n / 2) (c + c') = p451_C (n / 2) c + p451_C (n / 2) c' := by
      ext i j
      rfl
    rw [h, Matrix.mul_add, Matrix.add_mul]
  map_smul' r c := by
    have h : p451_C (n / 2) (r • c) = r • p451_C (n / 2) c := by
      ext i j
      rfl
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem p451_L_apply (n : ℕ) (c : Sym2 (Fin (n / 2)) → ZMod 2) :
    p451_L n c = p451_P n * p451_C (n / 2) c * (p451_P n).transpose := rfl

theorem p451_orth (n : ℕ) (c : Sym2 (Fin (n / 2)) → ZMod 2) :
    (1 + p451_L n c) * (1 + p451_L n c).transpose = 1 := by
  have hL : (p451_L n c).transpose = p451_L n c := by
    rw [p451_L_apply, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, p451_Ct,
      Matrix.mul_assoc]
  have hsq : p451_L n c * p451_L n c = 0 := by
    rw [p451_L_apply, Matrix.mul_assoc (p451_P n * p451_C (n / 2) c), ← Matrix.mul_assoc (p451_P n).transpose,
      ← Matrix.mul_assoc (p451_P n).transpose, p451_PtP, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
  have h2 : p451_L n c + p451_L n c = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  rw [Matrix.transpose_add, Matrix.transpose_one, hL, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, hsq, add_zero, add_assoc, h2, add_zero]

theorem p451_inj (n : ℕ) : Function.Injective (p451_L n) := by
  refine (injective_iff_map_eq_zero (p451_L n)).mpr ?_
  intro c hc
  have h1 : p451_Q n * (p451_L n c) * (p451_Q n).transpose = p451_C (n / 2) c := by
    rw [p451_L_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p451_QP, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, p451_QP, Matrix.transpose_one, Matrix.mul_one]
  rw [hc, Matrix.mul_zero, Matrix.zero_mul] at h1
  funext z
  induction z using Sym2.ind with
  | _ i j => exact (congrFun (congrFun h1 i) j).symm

theorem p451_lower (n : ℕ) : ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
    (W : Set (Matrix (Fin n) (Fin n) (ZMod 2))).Nonempty ∧
    (∀ A ∈ W, A * A.transpose = 1) ∧
    Module.finrank (ZMod 2) W.direction = (n / 2 + 1).choose 2 := by
  refine ⟨AffineSubspace.mk' 1 (LinearMap.range (p451_L n)), ⟨1, AffineSubspace.self_mem_mk' _ _⟩, ?_, ?_⟩
  · intro A hA
    rw [AffineSubspace.mem_mk'] at hA
    obtain ⟨c, hc⟩ := hA
    have hA' : A = 1 + p451_L n c := by
      rw [hc, vsub_eq_sub]
      abel
    rw [hA']
    exact p451_orth n c
  · rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj (p451_inj n),
      Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin]

end Mo319337Corrected

open OMA.S_mo_319337 Mo319337Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_319337.main := by
  refine ⟨⟨?_, ?_⟩, p451_lower⟩
  · obtain ⟨W, h1, h2, h3⟩ := p451_lower 4
    exact ⟨W, h1, h2, h3⟩
  · rintro k ⟨W, h1, h2, rfl⟩
    exact p451_upper W h1 h2
