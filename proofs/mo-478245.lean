import OMAStatements.S_mo_478245

import Mathlib

/-!
# Finitely many classes of integral symmetric matrices of a given nonzero determinant (Hermite reduction)

For a symmetric A of size n + 1 with corner entry a = A₀₀ let S(A)ᵢⱼ = a·Aᵢⱼ - A₀ᵢ·A₀ⱼ (integral Schur
complement); a·det S(A) = aⁿ·det A (`hrSchDet`). If a ≠ 0, every congruence of S(A) lifts to a congruence of A
that keeps a and makes |2·A₀ᵢ| ≤ |a| (`hrLift`).
Hermite bound (`hrHermite`): some matrix congruent to A has |a|^(n+1) ≤ K·|det A|; take |a| minimal in the class,
apply the induction hypothesis to S(A), lift, and compare with the entry obtained by swapping indices 0 and 1.
If a = 0 (`hrIso`): a nonzero entry A₀₁ of minimal absolute value divides row 0, hence det A; one shear and one
swap give a nonzero corner entry of absolute value ≤ 2·|det A|. Together (`hrPivot`): 0 < |a| ≤ K·|det A|.
Bounded representatives (`hrBounded`, induction on the size): every symmetric A with 0 < |det A| ≤ D is
congruent to a matrix all of whose entries are bounded by N(k, D). `main` takes for C the finite set of all
integral matrices with entries in [-N, N]. The even-diagonal hypothesis is not needed.
-/

namespace Mo478245Corrected
open OMA.S_mo_478245

theorem hrMk {k : ℕ} (U V B : Matrix (Fin k) (Fin k) ℤ) (h : U * V = 1) :
    OMA.S_mo_478245.Congruent (U * B * U.transpose) B :=
  ⟨⟨U, V, h, mul_eq_one_comm.1 h⟩, rfl⟩

theorem hrTrans {k : ℕ} {A B C : Matrix (Fin k) (Fin k) ℤ}
    (h1 : OMA.S_mo_478245.Congruent A B) (h2 : OMA.S_mo_478245.Congruent B C) : OMA.S_mo_478245.Congruent A C := by
  obtain ⟨U, rfl⟩ := h1
  obtain ⟨V, rfl⟩ := h2
  refine ⟨U * V, ?_⟩
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem hrSymm {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℤ}
    (h : OMA.S_mo_478245.Congruent A B) : OMA.S_mo_478245.Congruent B A := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨U⁻¹, ?_⟩
  have h1 : ((U⁻¹ : (Matrix (Fin k) (Fin k) ℤ)ˣ) : Matrix (Fin k) (Fin k) ℤ)
      * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := Units.inv_mul U
  have h2 : (U : Matrix (Fin k) (Fin k) ℤ).transpose
      * ((U⁻¹ : (Matrix (Fin k) (Fin k) ℤ)ˣ) : Matrix (Fin k) (Fin k) ℤ).transpose = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one, ← Matrix.mul_assoc, h1,
    Matrix.one_mul]

theorem hrRefl {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) : OMA.S_mo_478245.Congruent A A :=
  ⟨1, by rw [Units.val_one, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]⟩

theorem hrIsSymm {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℤ}
    (h : OMA.S_mo_478245.Congruent A B) (hB : B.IsSymm) : A.IsSymm := by
  obtain ⟨U, rfl⟩ := h
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
    Matrix.mul_assoc]

theorem hrDet {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℤ}
    (h : OMA.S_mo_478245.Congruent A B) : A.det = B.det := by
  obtain ⟨U, rfl⟩ := h
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [h] <;> ring

/-- simultaneous permutation of rows and columns -/
theorem hrPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (A : Matrix (Fin k) (Fin k) ℤ) :
    OMA.S_mo_478245.Congruent (A.submatrix σ σ) A := by
  have h := hrMk ((1 : Matrix (Fin k) (Fin k) ℤ).submatrix σ id)
    ((1 : Matrix (Fin k) (Fin k) ℤ).submatrix id σ) A (by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply])
  convert h using 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- add `u p` times row `i` to every row `p`, and the same for columns -/
theorem hrShear {k : ℕ} (i : Fin k) (u : Fin k → ℤ) (hu : u i = 0)
    (A : Matrix (Fin k) (Fin k) ℤ) :
    OMA.S_mo_478245.Congruent (Matrix.of fun p q => A p q + u p * A i q + u q * A p i + u p * u q * A i i) A := by
  let N : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun p q => if q = i then u p else 0
  have hN : N * N = 0 := by
    ext p q
    simp [N, Matrix.mul_apply, hu]
  have h := hrMk (1 + N) (1 - N) A (by
    have : (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
    rw [this, hN, sub_zero])
  convert h using 1
  have e : (1 + N) * A * (1 + N).transpose
      = A + N * A + A * N.transpose + N * A * N.transpose := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring
  rw [e]
  have e1 : ∀ p q, (N * A) p q = u p * A i q := by
    intro p q
    simp [N, Matrix.mul_apply]
  ext p q
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, e1]
  have e2 : (A * N.transpose) p q = u q * A p i := by
    simp [N, Matrix.mul_apply, mul_comm]
  have e3 : (N * A * N.transpose) p q = u p * u q * A i i := by
    rw [Matrix.mul_apply]
    simp only [e1]
    simp [N]
    ring
  rw [e2, e3, Matrix.of_apply]

/-- bordering by a one -/
def hrBd {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => ℤ)
      (Fin.cases (motive := fun _ => ℤ) 1 (fun _ => 0) j)
      (fun i' => Fin.cases (motive := fun _ => ℤ) 0 (fun j' => W i' j') j) i

theorem hrBd00 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) : hrBd W 0 0 = 1 := rfl
theorem hrBd0s {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : hrBd W 0 j.succ = 0 := rfl
theorem hrBds0 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : hrBd W i.succ 0 = 0 := rfl
theorem hrBdss {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    hrBd W i.succ j.succ = W i j := rfl

theorem hrBdMul {n : ℕ} (W V : Matrix (Fin n) (Fin n) ℤ) (h : W * V = 1) :
    hrBd W * hrBd V = 1 := by
  have h' : ∀ i j, ∑ k, W i k * V k j = (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
    intro i j
    rw [← h, Matrix.mul_apply]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [hrBd00, hrBd0s]
  · simp [hrBd00, hrBd0s, Matrix.one_apply, (Fin.succ_ne_zero j).symm]
  · simp [hrBds0]
  · simp [hrBds0, hrBdss, h', Matrix.one_apply]

/-- the integral Schur complement -/
def hrSch {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

theorem hrSchEq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    hrSch A = A 0 0 • A.submatrix Fin.succ Fin.succ
      - Matrix.vecMulVec (fun i : Fin n => A 0 i.succ) (fun i : Fin n => A 0 i.succ) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.submatrix_apply]
  rfl

theorem hrSchSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm) :
    (hrSch A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hrSch, Matrix.of_apply]
  rw [hA.apply i.succ j.succ]
  ring

theorem hrSchDet {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm) :
    A 0 0 * (hrSch A).det = A 0 0 ^ n * A.det := by
  let v : Fin (n + 1) → ℤ := Fin.cons 1 (fun _ => A 0 0)
  let c : Fin (n + 1) → ℤ := Fin.cons 0 (fun i => - A 0 i.succ)
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => v i * A i j
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => N i j + c i * N 0 j
  have h1 : N.det = A 0 0 ^ n * A.det := by
    have := Matrix.det_mul_column v A
    rw [Fin.prod_univ_succ] at this
    simpa [v, N] using this
  have h2 : P.det = N.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl (fun i j => rfl)
  have h3 : P.det = A 0 0 * (hrSch A).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have z : ∀ i : Fin n, P i.succ 0 = 0 := by
      intro i
      simp only [P, N, v, c, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
      rw [hA.apply 0 i.succ]
      ring
    have s : P.submatrix Fin.succ Fin.succ = hrSch A := by
      ext i j
      simp only [P, N, v, c, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hrSch,
        Matrix.submatrix_apply]
      ring
    have p : P 0 0 = A 0 0 := by
      simp [P, N, v, c]
    simp [z, s, p]
  rw [← h3, h2, h1]

theorem hrRound (x a : ℤ) (ha : a ≠ 0) : ∃ t : ℤ, |2 * (x + a * t)| ≤ |a| := by
  have h0 := Int.emod_nonneg x ha
  have h1 := Int.emod_lt_abs x ha
  have h2 := Int.emod_add_mul_ediv x a
  by_cases h : 2 * (x % a) ≤ |a|
  · refine ⟨-(x / a), ?_⟩
    have e : x + a * -(x / a) = x % a := by linear_combination -h2
    rw [e, abs_le]
    constructor <;> linarith
  · rcases abs_cases a with ⟨h3, _⟩ | ⟨h3, _⟩
    · refine ⟨-(x / a) - 1, ?_⟩
      have e : x + a * (-(x / a) - 1) = x % a - a := by linear_combination -h2
      rw [e, abs_le]
      constructor <;> linarith
    · refine ⟨-(x / a) + 1, ?_⟩
      have e : x + a * (-(x / a) + 1) = x % a + a := by linear_combination -h2
      rw [e, abs_le]
      constructor <;> linarith

theorem hrNonzero (x a : ℤ) (ha : a ≠ 0) : ∃ t : ℤ, x + a * t ≠ 0 ∧ |x + a * t| ≤ |a| := by
  have h0 := Int.emod_nonneg x ha
  have h1 := Int.emod_lt_abs x ha
  have h2 := Int.emod_add_mul_ediv x a
  by_cases h : x % a = 0
  · refine ⟨-(x / a) + 1, ?_⟩
    have e : x + a * (-(x / a) + 1) = a := by linear_combination -h2 + h
    rw [e]
    exact ⟨ha, le_refl _⟩
  · refine ⟨-(x / a), ?_⟩
    have e : x + a * -(x / a) = x % a := by linear_combination -h2
    rw [e, abs_of_nonneg h0]
    exact ⟨h, h1.le⟩

/-- lifting a congruence of the Schur complement -/
theorem hrLift {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hA : A.IsSymm)
    (ha : A 0 0 ≠ 0) {S : Matrix (Fin n) (Fin n) ℤ} (hS : OMA.S_mo_478245.Congruent S (hrSch A)) :
    ∃ B, OMA.S_mo_478245.Congruent B A ∧ B 0 0 = A 0 0 ∧ hrSch B = S ∧
      ∀ i : Fin n, |2 * B 0 i.succ| ≤ |A 0 0| := by
  obtain ⟨U, hU⟩ := hS
  obtain ⟨W, V, hWV, hVW⟩ := U
  simp only at hU
  let B1 := hrBd W * A * (hrBd W).transpose
  have c1 : OMA.S_mo_478245.Congruent B1 A := hrMk _ (hrBd V) A (hrBdMul W V hWV)
  have s1 : B1.IsSymm := hrIsSymm c1 hA
  have r0 : ∀ q, (hrBd W * A) 0 q = A 0 q := by
    intro q
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [hrBd00, hrBd0s]
  have rs : ∀ (i : Fin n) q, (hrBd W * A) i.succ q = ∑ k : Fin n, W i k * A k.succ q := by
    intro i q
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [hrBds0, hrBdss]
  have b00 : B1 0 0 = A 0 0 := by
    simp only [B1]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [hrBd00, hrBd0s, r0]
  have b0s : (fun j : Fin n => B1 0 j.succ) = W.mulVec (fun i : Fin n => A 0 i.succ) := by
    ext j
    simp only [B1]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [hrBds0, hrBdss, r0, Matrix.mulVec, dotProduct, mul_comm]
  have bss : B1.submatrix Fin.succ Fin.succ
      = W * A.submatrix Fin.succ Fin.succ * W.transpose := by
    ext i j
    simp only [B1, Matrix.submatrix_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
    simp [hrBds0, hrBdss, rs, Matrix.mul_apply]
  have sch1 : hrSch B1 = S := by
    rw [hU, hrSchEq, hrSchEq, b00, b0s, bss, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  choose t ht using fun i : Fin n => hrRound (B1 0 i.succ) (A 0 0) ha
  let u : Fin (n + 1) → ℤ := Fin.cons 0 t
  have u0 : u 0 = 0 := rfl
  have us : ∀ i : Fin n, u i.succ = t i := fun i => rfl
  refine ⟨_, hrTrans (hrShear 0 u u0 B1) c1, ?_, ?_, ?_⟩
  · simp only [Matrix.of_apply, u0, b00]
    ring
  · rw [← sch1]
    ext i j
    simp only [hrSch, Matrix.of_apply, u0, us]
    rw [s1.apply 0 i.succ]
    ring
  · intro i
    have h := ht i
    simp only [Matrix.of_apply, u0, us, b00]
    have e : B1 0 i.succ + 0 * B1 0 i.succ + t i * A 0 0 + 0 * t i * A 0 0
        = B1 0 i.succ + A 0 0 * t i := by ring
    rw [e]
    exact h

theorem hrMin {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have h' : ∃ n, ∃ x, P x ∧ f x = n := by
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, hf⟩ := Nat.find_spec h'
  exact ⟨x, hx, fun y hy => hf ▸ Nat.find_min' h' ⟨y, hy, rfl⟩⟩

theorem hrAbs {x y : ℤ} (h : x.natAbs ≤ y.natAbs) : |x| ≤ |y| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- the isotropic case -/
theorem hrIso {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ} (hA : A.IsSymm)
    (hd : A.det ≠ 0) (h0 : A 0 0 = 0) :
    ∃ B, OMA.S_mo_478245.Congruent B A ∧ B 0 0 ≠ 0 ∧ |B 0 0| ≤ 2 * |A.det| := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  have ex : ∃ X, OMA.S_mo_478245.Congruent X A ∧ X 0 0 = 0 ∧ X 0 1 ≠ 0 := by
    have : ∃ j, A 0 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hd (Matrix.det_eq_zero_of_row_eq_zero 0 hc)
    obtain ⟨j, hj⟩ := this
    have hj0 : (0 : Fin (m + 2)) ≠ j := by
      rintro rfl
      exact hj h0
    refine ⟨_, hrPerm (Equiv.swap 1 j) A, ?_, ?_⟩
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne h01 hj0]
      exact h0
    · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne h01 hj0, Equiv.swap_apply_left]
      exact hj
  obtain ⟨X, ⟨hX, X0, X1⟩, hmin⟩ := hrMin
    (fun X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ => OMA.S_mo_478245.Congruent X A ∧ X 0 0 = 0 ∧ X 0 1 ≠ 0)
    (fun X => (X 0 1).natAbs) ex
  have sX : X.IsSymm := hrIsSymm hX hA
  have hdvd : ∀ j, X 0 1 ∣ X 0 j := by
    intro j
    by_contra hj
    have hj0 : (0 : Fin (m + 2)) ≠ j := by
      rintro rfl
      exact hj (by rw [X0]; exact dvd_zero _)
    have hj1 : (1 : Fin (m + 2)) ≠ j := by
      rintro rfl
      exact hj (dvd_refl _)
    let u : Fin (m + 2) → ℤ := fun p => if p = j then -(X 0 j / X 0 1) else 0
    have u0 : u 0 = 0 := if_neg hj0
    have u1 : u 1 = 0 := if_neg hj1
    have uj : u j = -(X 0 j / X 0 1) := if_pos rfl
    have hr : X 0 j % X 0 1 ≠ 0 := fun h => hj (Int.dvd_of_emod_eq_zero h)
    have h2 := Int.emod_add_mul_ediv (X 0 j) (X 0 1)
    have hY := hrShear 1 u u1 X
    have hZ := hrTrans (hrPerm (Equiv.swap 1 j) _) (hrTrans hY hX)
    have z1 : ((Matrix.of fun p q => X p q + u p * X 1 q + u q * X p 1
        + u p * u q * X 1 1).submatrix (Equiv.swap 1 j) (Equiv.swap 1 j)) 0 1
        = X 0 j % X 0 1 := by
      rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne h01 hj0, Equiv.swap_apply_left,
        Matrix.of_apply, u0, uj]
      linear_combination -h2
    have z0 : ((Matrix.of fun p q => X p q + u p * X 1 q + u q * X p 1
        + u p * u q * X 1 1).submatrix (Equiv.swap 1 j) (Equiv.swap 1 j)) 0 0 = 0 := by
      rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne h01 hj0,
        Matrix.of_apply, u0, X0]
      ring
    have h3 := hmin _ ⟨hZ, z0, by rw [z1]; exact hr⟩
    simp only [z1] at h3
    have h4 := hrAbs h3
    rw [abs_of_nonneg (Int.emod_nonneg _ X1)] at h4
    exact absurd (Int.emod_lt_abs (X 0 j) X1) (not_lt.2 h4)
  have hdet : X 0 1 ∣ A.det := by
    rw [← hrDet hX, Matrix.det_succ_row_zero]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (Dvd.dvd.mul_left (hdvd j) _) _
  have hle : |X 0 1| ≤ |A.det| :=
    Int.le_of_dvd (abs_pos.2 hd) ((abs_dvd_abs _ _).2 hdet)
  obtain ⟨c, c0, c1⟩ := hrNonzero (X 1 1) (2 * X 0 1) (mul_ne_zero two_ne_zero X1)
  let u : Fin (m + 2) → ℤ := fun p => if p = 1 then c else 0
  have u0 : u 0 = 0 := if_neg h01
  have u1 : u 1 = c := if_pos rfl
  have hZ := hrTrans (hrPerm (Equiv.swap 0 1) _) (hrTrans (hrShear 0 u u0 X) hX)
  refine ⟨_, hZ, ?_⟩
  have z : ((Matrix.of fun p q => X p q + u p * X 0 q + u q * X p 0
        + u p * u q * X 0 0).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) 0 0
        = X 1 1 + 2 * X 0 1 * c := by
    rw [Matrix.submatrix_apply, Equiv.swap_apply_left, Matrix.of_apply, u1, X0, sX.apply 0 1]
    ring
  rw [z]
  refine ⟨c0, c1.trans ?_⟩
  rw [abs_mul, abs_two]
  linarith

theorem hrArith (n : ℕ) (a c s d K : ℤ) (ha : 0 < a) (h1 : a * a ≤ 2 * c)
    (h2 : c ^ n ≤ K * s) (h3 : a * s = a ^ n * d) : a ^ (n + 1) ≤ 2 ^ n * K * d := by
  have h4 : (a * a) ^ n ≤ (2 * c) ^ n := pow_le_pow_left₀ (mul_nonneg ha.le ha.le) h1 n
  have h5 : (2 * c) ^ n ≤ 2 ^ n * (K * s) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : a * (a * a) ^ n ≤ a * (2 ^ n * (K * s)) :=
    mul_le_mul_of_nonneg_left (h4.trans h5) ha.le
  have h7 : a ^ n * a ^ (n + 1) ≤ a ^ n * (2 ^ n * K * d) := by
    calc a ^ n * a ^ (n + 1) = a * (a * a) ^ n := by rw [mul_pow]; ring
      _ ≤ a * (2 ^ n * (K * s)) := h6
      _ = 2 ^ n * K * (a * s) := by ring
      _ = a ^ n * (2 ^ n * K * d) := by rw [h3]; ring
  exact le_of_mul_le_mul_left h7 (pow_pos ha n)

/-- Hermite's bound for the smallest value -/
theorem hrHermite (n : ℕ) : ∃ K : ℤ, 0 < K ∧ ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
    A.IsSymm → A.det ≠ 0 → ∃ B, OMA.S_mo_478245.Congruent B A ∧ |B 0 0| ^ (n + 1) ≤ K * |A.det| := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, fun A _ _ => ⟨A, hrRefl A, ?_⟩⟩
    rw [Matrix.det_succ_row_zero]
    simp
  | succ n ih =>
    obtain ⟨K, hK, ih⟩ := ih
    refine ⟨2 ^ (n + 1) * K, by positivity, fun A hA hd => ?_⟩
    by_cases hz : ∃ B, OMA.S_mo_478245.Congruent B A ∧ B 0 0 = 0
    · obtain ⟨B, hB, h0⟩ := hz
      refine ⟨B, hB, ?_⟩
      rw [h0, abs_zero, zero_pow (Nat.succ_ne_zero _)]
      positivity
    · push Not at hz
      obtain ⟨X, hX, hmin⟩ := hrMin
        (fun X : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ => OMA.S_mo_478245.Congruent X A)
        (fun X => (X 0 0).natAbs) ⟨A, hrRefl A⟩
      have sX := hrIsSymm hX hA
      have a0 := hz X hX
      have hS := hrSchDet sX
      rw [hrDet hX] at hS
      have dS : (hrSch X).det ≠ 0 := by
        intro h
        rw [h, mul_zero] at hS
        exact mul_ne_zero (pow_ne_zero _ a0) hd hS.symm
      obtain ⟨S, cS, bS⟩ := ih (hrSch X) (hrSchSymm sX) dS
      obtain ⟨Y, cY, Y0, sY, bY⟩ := hrLift sX a0 cS
      refine ⟨X, hX, ?_⟩
      have m1 := hmin _ (hrTrans (hrPerm (Equiv.swap 0 1) Y) (hrTrans cY hX))
      simp only [Matrix.submatrix_apply, Equiv.swap_apply_left] at m1
      have m2 := hrAbs m1
      have b1 := bY 0
      have e1 : S 0 0 = X 0 0 * Y 1 1 - Y 0 1 * Y 0 1 := by
        rw [← sY, ← Y0]
        rfl
      have b1' : |2 * Y 0 1| ≤ |X 0 0| := b1
      have k1 : |X 0 0| * |X 0 0| ≤ 2 * |S 0 0| := by
        have g1 : |X 0 0| * |X 0 0| ≤ |X 0 0| * |Y 1 1| :=
          mul_le_mul_of_nonneg_left m2 (abs_nonneg _)
        have g2 : |X 0 0| * |Y 1 1| ≤ |S 0 0| + Y 0 1 * Y 0 1 := by
          rw [← abs_mul, show X 0 0 * Y 1 1 = S 0 0 + Y 0 1 * Y 0 1 by rw [e1]; ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul_self]
        have g3 : |2 * Y 0 1| * |2 * Y 0 1| ≤ |X 0 0| * |X 0 0| :=
          mul_le_mul b1' b1' (abs_nonneg _) (abs_nonneg _)
        rw [abs_mul_abs_self] at g3
        linarith [mul_self_nonneg (X 0 0), abs_mul_abs_self (X 0 0), abs_nonneg (S 0 0)]
      refine hrArith (n + 1) |X 0 0| |S 0 0| |(hrSch X).det| |A.det| K (abs_pos.2 a0) k1 bS ?_
      rw [← abs_mul, hS, abs_mul, abs_pow]

/-- a nonzero bounded value -/
theorem hrPivot (n : ℕ) : ∃ K : ℤ, 0 < K ∧ ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
    A.IsSymm → A.det ≠ 0 → ∃ B, OMA.S_mo_478245.Congruent B A ∧ B 0 0 ≠ 0 ∧ |B 0 0| ≤ K * |A.det| := by
  obtain ⟨K, hK, h⟩ := hrHermite n
  refine ⟨K + 2, by linarith, fun A hA hd => ?_⟩
  obtain ⟨B, hB, hb⟩ := h A hA hd
  have pd : 0 < |A.det| := abs_pos.2 hd
  by_cases b0 : B 0 0 = 0
  · cases n with
    | zero =>
      exfalso
      apply hd
      rw [← hrDet hB, Matrix.det_succ_row_zero]
      simp [b0]
    | succ m =>
      have dB := hrDet hB
      obtain ⟨C, hC, c0, c1⟩ := hrIso (hrIsSymm hB hA) (by rw [dB]; exact hd) b0
      refine ⟨C, hrTrans hC hB, c0, ?_⟩
      rw [dB] at c1
      have := mul_pos hK pd
      linarith
  · refine ⟨B, hB, b0, ?_⟩
    have p1 : 1 ≤ |B 0 0| := Int.one_le_abs b0
    have p2 : |B 0 0| ≤ |B 0 0| ^ (n + 1) := le_self_pow₀ p1 (Nat.succ_ne_zero n)
    linarith

theorem hrBounded (k : ℕ) : ∀ D : ℤ, ∃ N : ℤ, ∀ A : Matrix (Fin k) (Fin k) ℤ,
    A.IsSymm → A.det ≠ 0 → |A.det| ≤ D → ∃ B, OMA.S_mo_478245.Congruent B A ∧ ∀ i j, |B i j| ≤ N := by
  induction k with
  | zero => exact fun D => ⟨0, fun A _ _ _ => ⟨A, hrRefl A, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro D
    obtain ⟨K, hK, hp⟩ := hrPivot n
    obtain ⟨N, hN⟩ := ih ((K * D) ^ n * D)
    refine ⟨K * D + |N| + (K * D) * (K * D), fun A hA hd hD => ?_⟩
    obtain ⟨X, hX, a0, ha⟩ := hp A hA hd
    have sX := hrIsSymm hX hA
    have hS := hrSchDet sX
    rw [hrDet hX] at hS
    have dS : (hrSch X).det ≠ 0 := by
      intro h
      rw [h, mul_zero] at hS
      exact mul_ne_zero (pow_ne_zero _ a0) hd hS.symm
    have p1 : 1 ≤ |X 0 0| := Int.one_le_abs a0
    have aM : |X 0 0| ≤ K * D := ha.trans (mul_le_mul_of_nonneg_left hD hK.le)
    have M0 : 0 ≤ K * D := by linarith
    have bS : |(hrSch X).det| ≤ (K * D) ^ n * D := by
      have h1 : |X 0 0| * |(hrSch X).det| = |X 0 0| ^ n * |A.det| := by
        rw [← abs_mul, hS, abs_mul, abs_pow]
      calc |(hrSch X).det| ≤ |X 0 0| * |(hrSch X).det| :=
            le_mul_of_one_le_left (abs_nonneg _) p1
        _ = |X 0 0| ^ n * |A.det| := h1
        _ ≤ (K * D) ^ n * D :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) aM n) hD (abs_nonneg _)
              (pow_nonneg M0 n)
    obtain ⟨S, cS, hSN⟩ := hN (hrSch X) (hrSchSymm sX) dS bS
    obtain ⟨Y, cY, Y0, sY, bY⟩ := hrLift sX a0 cS
    have hY := hrTrans cY hX
    have symY := hrIsSymm hY hA
    have q0 := mul_nonneg M0 M0
    have n0 := abs_nonneg N
    have row : ∀ i : Fin n, |Y 0 i.succ| ≤ K * D := by
      intro i
      have h := bY i
      rw [abs_mul, abs_two] at h
      linarith [abs_nonneg (Y 0 i.succ)]
    refine ⟨Y, hY, fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rw [Y0]
      linarith
    · linarith [row j]
    · rw [symY.apply 0 i.succ]
      linarith [row i]
    · have e : X 0 0 * Y i.succ j.succ = S i j + Y 0 i.succ * Y 0 j.succ := by
        rw [← sY, ← Y0]
        simp only [hrSch, Matrix.of_apply]
        ring
      calc |Y i.succ j.succ| ≤ |X 0 0| * |Y i.succ j.succ| :=
            le_mul_of_one_le_left (abs_nonneg _) p1
        _ = |S i j + Y 0 i.succ * Y 0 j.succ| := by rw [← abs_mul, e]
        _ ≤ |S i j| + |Y 0 i.succ * Y 0 j.succ| := abs_add_le _ _
        _ ≤ |N| + (K * D) * (K * D) := by
            rw [abs_mul]
            exact add_le_add ((hSN i j).trans (le_abs_self N))
              (mul_le_mul (row i) (row j) (abs_nonneg _) M0)
        _ ≤ K * D + |N| + (K * D) * (K * D) := by linarith

end Mo478245Corrected

open OMA.S_mo_478245 Mo478245Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_478245.main := by
  intro k d hd
  obtain ⟨N, hN⟩ := hrBounded k |d|
  have hfin : Set.Finite {B : Matrix (Fin k) (Fin k) ℤ | ∀ i j, |B i j| ≤ N} := by
    have h : Set.Finite (Set.pi Set.univ fun _ : Fin k =>
        Set.pi Set.univ fun _ : Fin k => Set.Icc (-N) N) :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-N) N
    refine h.subset ?_
    intro B hB i _ j _
    exact abs_le.1 (hB i j)
  refine ⟨hfin.toFinset, fun A hA _ hdet => ?_⟩
  obtain ⟨B, hB, hb⟩ := hN A hA (by rw [hdet]; exact hd) (le_of_eq (congrArg abs hdet))
  exact ⟨B, hfin.mem_toFinset.2 hb, hrSymm hB⟩
