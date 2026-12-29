import OMAStatements.S_mo_471487

import Mathlib

/-!
# mo-471487: maximum of a sum of terms zᵀX(PᵢX+1)⁻¹z over trace-one PSD matrices, and its dual value

Second part: with r = (PX+1)⁻¹z, wᵀPw + (z−Pw)ᵀX(z−Pw) = zᵀXr + dᵀ(P+PXP)d for d = w − Xr (weak duality, with
tr(XS) ≤ sup of uᵀSu over unit u for PSD trace-one X); a maximizer exists by compactness; along a segment
term(Y) − term(X) = r_Xᵀ(Y−X)r_Y, which gives the first-order condition; at w = Xr equality holds.
First part: P = BᴴB, det(1 + BXBᴴ) ≠ 0, Schur complement and the push-through identity.
-/

namespace Mo471487Corrected
open OMA.S_mo_471487 Matrix

theorem p549_exB {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, P = Bᴴ * B := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.PosSemidef.nonneg hP)
  exact ⟨B, hB⟩

theorem p549_one (M : Matrix Unit Unit ℝ) : Mᴴ = M := by
  ext i j
  rfl

theorem p549_qnn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (d : Matrix (Fin n) Unit ℝ) : 0 ≤ (dᴴ * A * d) () () :=
  (Matrix.PosSemidef.conjTranspose_mul_mul_same hA d).diag_nonneg

theorem p549_isUnit {n : ℕ} {P X : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (hX : X.PosSemidef) : IsUnit (P * X + 1) := by
  obtain ⟨B, rfl⟩ := p549_exB P hP
  rw [Matrix.isUnit_iff_isUnit_det, add_comm, Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
  have h : (1 + B * X * Bᴴ).PosDef :=
    Matrix.PosDef.add_posSemidef Matrix.PosDef.one (Matrix.PosSemidef.mul_mul_conjTranspose_same hX B)
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit h)

theorem p549_Ur {n : ℕ} {P X : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit (P * X + 1))
    (z : Matrix (Fin n) Unit ℝ) :
    P * (X * ((P * X + 1)⁻¹ * z)) + (P * X + 1)⁻¹ * z = z := by
  have h1 := Matrix.mul_nonsing_inv (P * X + 1) ((Matrix.isUnit_iff_isUnit_det _).mp h)
  calc P * (X * ((P * X + 1)⁻¹ * z)) + (P * X + 1)⁻¹ * z
      = (P * X + 1) * ((P * X + 1)⁻¹ * z) := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = ((P * X + 1) * (P * X + 1)⁻¹) * z := (Matrix.mul_assoc _ _ _).symm
    _ = z := by rw [h1, Matrix.one_mul]

theorem p549_term_eq {n : ℕ} (z : Matrix (Fin n) Unit ℝ) (P X : Matrix (Fin n) (Fin n) ℝ) :
    term z P X = (zᴴ * (X * ((P * X + 1)⁻¹ * z))) () () := by
  unfold term
  rw [Matrix.mul_assoc, Matrix.mul_assoc]

theorem p549_weak_alg {n : ℕ} {P X : Matrix (Fin n) (Fin n) ℝ} (hP : Pᴴ = P) (hX : Xᴴ = X)
    (r d : Matrix (Fin n) Unit ℝ) :
    (X * r + d)ᴴ * P * (X * r + d) + (r - P * d)ᴴ * X * (r - P * d)
      = (P * (X * r) + r)ᴴ * (X * r) + dᴴ * (P + P * X * P) * d := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP, hX,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

theorem p549_weak_term {n : ℕ} {P X : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (hX : X.PosSemidef) (z w : Matrix (Fin n) Unit ℝ) :
    term z P X ≤ (wᴴ * P * w) () () + ((z - P * w)ᴴ * X * (z - P * w)) () () := by
  have hr := p549_Ur (p549_isUnit hP hX) z
  rw [p549_term_eq]
  generalize (P * X + 1)⁻¹ * z = r at hr ⊢
  have key := p549_weak_alg hP.isHermitian.eq hX.isHermitian.eq r (w - X * r)
  have hw : X * r + (w - X * r) = w := by abel
  have hz : r - P * (w - X * r) = z - P * w := by
    rw [Matrix.mul_sub, ← hr]
    abel
  rw [hw, hz, hr] at key
  have hPP : (P + P * X * P).PosSemidef := by
    have h2 := Matrix.PosSemidef.mul_mul_conjTranspose_same hX P
    rw [hP.isHermitian.eq] at h2
    exact Matrix.PosSemidef.add hP h2
  have e := congrFun (congrFun key ()) ()
  simp only [Matrix.add_apply] at e
  rw [e]
  linarith [p549_qnn hPP (w - X * r)]

theorem p549_res_alg {n : ℕ} {P X Y : Matrix (Fin n) (Fin n) ℝ} (hP : Pᴴ = P) (hX : Xᴴ = X)
    (z r s : Matrix (Fin n) Unit ℝ) (hr : P * (X * r) + r = z) (hs : P * (Y * s) + s = z) :
    zᴴ * (Y * s) - zᴴ * (X * r) = rᴴ * (Y - X) * s := by
  have h1 : zᴴ * (X * r) = rᴴ * (X * z) := by
    have h2 := p549_one (zᴴ * (X * r))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX] at h2
    rw [← h2, Matrix.mul_assoc]
  have a : zᴴ = (P * (X * r) + r)ᴴ := by rw [hr]
  have b : X * z = X * (P * (Y * s) + s) := by rw [hs]
  rw [h1, a, b]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hP, hX,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

theorem p549_resolvent {n : ℕ} {P X Y : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (z : Matrix (Fin n) Unit ℝ) :
    term z P Y - term z P X
      = (((P * X + 1)⁻¹ * z)ᴴ * (Y - X) * ((P * Y + 1)⁻¹ * z)) () () := by
  have hr := p549_Ur (p549_isUnit hP hX) z
  have hs := p549_Ur (p549_isUnit hP hY) z
  rw [p549_term_eq, p549_term_eq, ← p549_res_alg hP.isHermitian.eq hX.isHermitian.eq z _ _ hr hs]
  rfl

theorem p549_split_alg {n : ℕ} {P X : Matrix (Fin n) (Fin n) ℝ} (hP : Pᴴ = P) (hX : Xᴴ = X)
    (z r : Matrix (Fin n) Unit ℝ) (hr : P * (X * r) + r = z) :
    zᴴ * (X * r) = (X * r)ᴴ * P * (X * r) + rᴴ * X * r := by
  have a : zᴴ = (P * (X * r) + r)ᴴ := by rw [hr]
  rw [a]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hP, hX,
    Matrix.add_mul, Matrix.mul_assoc]

theorem p549_term_split {n : ℕ} {P X : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (hX : X.PosSemidef) (z : Matrix (Fin n) Unit ℝ) :
    term z P X = ((X * ((P * X + 1)⁻¹ * z))ᴴ * P * (X * ((P * X + 1)⁻¹ * z))) () ()
      + (((P * X + 1)⁻¹ * z)ᴴ * X * ((P * X + 1)⁻¹ * z)) () () := by
  have hr := p549_Ur (p549_isUnit hP hX) z
  rw [p549_term_eq, p549_split_alg hP.isHermitian.eq hX.isHermitian.eq z _ hr]
  rfl

theorem p549_unit11 (M : Matrix Unit Unit ℝ) : M.PosSemidef ↔ 0 ≤ M () () := by
  have h0 : M = Matrix.diagonal (fun _ : Unit => M () ()) := by
    ext i j
    exact (Matrix.diagonal_apply_eq _ _).symm
  constructor
  · intro h
    exact h.diag_nonneg
  · intro h
    rw [h0]
    exact Matrix.PosSemidef.diagonal (fun _ => h)

theorem p549_push {n : ℕ} (B X : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit (B * X * Bᴴ + 1))
    (hU : IsUnit (Bᴴ * B * X + 1)) :
    Bᴴ * (B * X * Bᴴ + 1)⁻¹ * (B * X) = 1 - (Bᴴ * B * X + 1)⁻¹ := by
  have hA1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hU1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have h1 : (Bᴴ * B * X + 1) * Bᴴ = Bᴴ * (B * X * Bᴴ + 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  generalize (B * X * Bᴴ + 1)⁻¹ = Ai at hA1 ⊢
  have h2 : (Bᴴ * B * X + 1) * (Bᴴ * Ai * (B * X)) = (Bᴴ * B * X + 1) - 1 := by
    calc (Bᴴ * B * X + 1) * (Bᴴ * Ai * (B * X))
        = ((Bᴴ * B * X + 1) * Bᴴ) * Ai * (B * X) := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * ((B * X * Bᴴ + 1) * Ai) * (B * X) := by
          rw [h1]
          simp only [Matrix.mul_assoc]
      _ = (Bᴴ * B * X + 1) - 1 := by
          rw [hA1, Matrix.mul_one, add_sub_cancel_right, Matrix.mul_assoc]
  calc Bᴴ * Ai * (B * X)
      = ((Bᴴ * B * X + 1)⁻¹ * (Bᴴ * B * X + 1)) * (Bᴴ * Ai * (B * X)) := by rw [hU1, Matrix.one_mul]
    _ = (Bᴴ * B * X + 1)⁻¹ * ((Bᴴ * B * X + 1) * (Bᴴ * Ai * (B * X))) := Matrix.mul_assoc _ _ _
    _ = (Bᴴ * B * X + 1)⁻¹ * ((Bᴴ * B * X + 1) - 1) := by rw [h2]
    _ = 1 - (Bᴴ * B * X + 1)⁻¹ := by rw [Matrix.mul_sub, hU1, Matrix.mul_one]

theorem p549_schur {n : ℕ} (z : Matrix (Fin n) Unit ℝ) (B X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosSemidef) (t : ℝ) :
    (constraint z B X t).PosSemidef ↔ t ≤ term z (Bᴴ * B) X := by
  unfold constraint
  have hA : (B * X * Bᴴ + 1).PosDef :=
    Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.mul_mul_conjTranspose_same hX B) Matrix.PosDef.one
  have : Invertible (B * X * Bᴴ + 1) := (Matrix.PosDef.isUnit hA).invertible
  rw [Matrix.PosDef.fromBlocks₁₁ _ _ hA, p549_unit11]
  have hU := p549_isUnit (Matrix.posSemidef_conjTranspose_mul_self B) hX
  have hp := p549_push B X (Matrix.PosDef.isUnit hA) hU
  have key : zᴴ * X * z - (B * X * z)ᴴ * (B * X * Bᴴ + 1)⁻¹ * (B * X * z)
      = zᴴ * (X * (Bᴴ * B * X + 1)⁻¹) * z := by
    have e1 : (B * X * z)ᴴ * (B * X * Bᴴ + 1)⁻¹ * (B * X * z)
        = zᴴ * X * (Bᴴ * (B * X * Bᴴ + 1)⁻¹ * (B * X)) * z := by
      simp only [Matrix.conjTranspose_mul, hX.isHermitian.eq, Matrix.mul_assoc]
    rw [e1, hp]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have k := congrFun (congrFun key ()) ()
  rw [Matrix.sub_apply] at k
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq]
  unfold term
  constructor <;> intro h <;> linarith

theorem p549_old : ∀ (n N : ℕ) (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ), (∀ i, (P i).PosSemidef) →
    ∃ B : Fin N → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, P i = (B i)ᴴ * B i) ∧
      (∀ X, X.PosSemidef → ∀ i, IsUnit (P i * X + 1)) ∧
      (∀ X (t : Fin N → ℝ), X.PosSemidef →
        ((∀ i, (constraint z (B i) X (t i)).PosSemidef) ↔
        (∀ i, t i ≤ term z (P i) X))) ∧
      (∀ X, domain X → ∀ v : ℝ,
        (∃ t : Fin N → ℝ,
          (∀ i, (constraint z (B i) X (t i)).PosSemidef) ∧ v ≤ ∑ i, t i) ↔
        v ≤ ∑ i, term z (P i) X) ∧
      (∀ X,
        (domain X ∧ ∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) ↔
        (∃ t : Fin N → ℝ, domain X ∧
          (∀ i, (constraint z (B i) X (t i)).PosSemidef) ∧
          ∀ Y (s : Fin N → ℝ), domain Y → (∀ i, (constraint z (B i) Y (s i)).PosSemidef) →
            (∑ i, s i) ≤ ∑ i, t i)) := by
  intro n N z P hP
  choose B hB using fun i => p549_exB (P i) (hP i)
  have S : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef → ∀ (i : Fin N) (t : ℝ),
      ((constraint z (B i) X t).PosSemidef ↔ t ≤ term z (P i) X) := by
    intro X hX i t
    rw [hB i]
    exact p549_schur z (B i) X hX t
  refine ⟨B, hB, fun X hX i => p549_isUnit (hP i) hX, ?_, ?_, ?_⟩
  · intro X t hX
    exact forall_congr' (fun i => S X hX i (t i))
  · intro X hX v
    constructor
    · rintro ⟨t, ht, hv⟩
      exact hv.trans (Finset.sum_le_sum fun i _ => (S X hX.1 i (t i)).mp (ht i))
    · intro hv
      exact ⟨fun i => term z (P i) X, fun i => (S X hX.1 i _).mpr le_rfl, hv⟩
  · intro X
    constructor
    · rintro ⟨hX, hmax⟩
      refine ⟨fun i => term z (P i) X, hX, fun i => (S X hX.1 i _).mpr le_rfl, fun Y s hY hs => ?_⟩
      exact (Finset.sum_le_sum fun i _ => (S Y hY.1 i (s i)).mp (hs i)).trans (hmax Y hY)
    · rintro ⟨t, hX, ht, hmax⟩
      refine ⟨hX, fun Y hY => ?_⟩
      have h1 := hmax Y (fun i => term z (P i) Y) hY (fun i => (S Y hY.1 i _).mpr le_rfl)
      exact h1.trans (Finset.sum_le_sum fun i _ => (S X hX.1 i (t i)).mp (ht i))

theorem p549_dot {n : ℕ} (a b : Matrix (Fin n) Unit ℝ) :
    (aᴴ * b) () () = ∑ j, a j () * b j () := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]

theorem p549_cs {n : ℕ} (a b : Matrix (Fin n) Unit ℝ) :
    ((aᴴ * b) () ()) ^ 2 ≤ (aᴴ * a) () () * (bᴴ * b) () () := by
  rw [p549_dot, p549_dot, p549_dot]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => a j ()) (fun j => b j ())
  simp only [pow_two] at h ⊢
  exact h

theorem p549_bdd {n N : ℕ} (q : Fin N → Matrix (Fin n) Unit ℝ) :
    BddAbove {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
      s = ∑ i, (((q i)ᴴ * u) () ()) ^ 2} := by
  refine ⟨∑ i, ((q i)ᴴ * q i) () (), ?_⟩
  rintro s ⟨u, hu, rfl⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have h := p549_cs (q i) u
  rw [hu, mul_one] at h
  exact h

theorem p549_scale {n N : ℕ} (q : Fin N → Matrix (Fin n) Unit ℝ) (b : Matrix (Fin n) Unit ℝ) :
    ∑ i, (((q i)ᴴ * b) () ()) ^ 2 ≤ (bᴴ * b) () () *
      sSup {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
        s = ∑ i, (((q i)ᴴ * u) () ()) ^ 2} := by
  have hc0 : 0 ≤ (bᴴ * b) () () := by
    rw [p549_dot]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hcs := fun i => p549_cs (q i) b
  generalize hcb : (bᴴ * b) () () = c at hc0 hcs ⊢
  rcases hc0.eq_or_lt with hc | hc
  · rw [← hc, zero_mul]
    refine Finset.sum_nonpos fun i _ => ?_
    have h := hcs i
    rw [← hc, mul_zero] at h
    exact h
  · obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 < s ∧ s * s = c :=
      ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, Real.mul_self_sqrt hc.le⟩
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    have e : ∀ a : Matrix (Fin n) Unit ℝ, (aᴴ * (s⁻¹ • b)) () () = s⁻¹ * (aᴴ * b) () () := by
      intro a
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hu1 : ((s⁻¹ • b)ᴴ * (s⁻¹ • b)) () () = 1 := by
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, e,
        hcb, ← hss]
      linear_combination (s * s⁻¹ + 1) * hinv
    have hmem : (∑ i, (((q i)ᴴ * (s⁻¹ • b)) () ()) ^ 2) ∈ {t : ℝ | ∃ u : Matrix (Fin n) Unit ℝ,
        (uᴴ * u) () () = 1 ∧ t = ∑ i, (((q i)ᴴ * u) () ()) ^ 2} := ⟨s⁻¹ • b, hu1, rfl⟩
    have h1 := le_csSup (p549_bdd q) hmem
    have h2 : ∑ i, (((q i)ᴴ * b) () ()) ^ 2 = c * ∑ i, (((q i)ᴴ * (s⁻¹ • b)) () ()) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e, ← hss]
      linear_combination (-(((q i)ᴴ * b) () ()) ^ 2 * (1 + s * s⁻¹)) * hinv
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hc.le

theorem p549_trace_le {n N : ℕ} (q : Fin N → Matrix (Fin n) Unit ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (htr : X.trace = 1) :
    ∑ i, ((q i)ᴴ * X * q i) () () ≤
      sSup {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
        s = ∑ i, (((q i)ᴴ * u) () ()) ^ 2} := by
  obtain ⟨B, rfl⟩ := p549_exB X hX
  obtain ⟨b, hb⟩ : ∃ b : Fin n → Matrix (Fin n) Unit ℝ, ∀ k j, b k j () = B k j :=
    ⟨fun k => Matrix.of fun j _ => B k j, fun _ _ => rfl⟩
  have hbk : ∀ (a : Matrix (Fin n) Unit ℝ) (k : Fin n), (B * a) k () = (aᴴ * b k) () () := by
    intro a k
    rw [p549_dot, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hb, mul_comm]
  have f1 : ∀ a : Matrix (Fin n) Unit ℝ, (aᴴ * (Bᴴ * B) * a) () () = ∑ k, ((aᴴ * b k) () ()) ^ 2 := by
    intro a
    have h0 : aᴴ * (Bᴴ * B) * a = (B * a)ᴴ * (B * a) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h0, p549_dot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hbk a k, pow_two]
  have f2 : (Bᴴ * B).trace = ∑ k, ((b k)ᴴ * b k) () () := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hb]
    exact Finset.sum_comm
  calc ∑ i, ((q i)ᴴ * (Bᴴ * B) * q i) () ()
      = ∑ i, ∑ k, (((q i)ᴴ * b k) () ()) ^ 2 := Finset.sum_congr rfl (fun i _ => f1 (q i))
    _ = ∑ k, ∑ i, (((q i)ᴴ * b k) () ()) ^ 2 := Finset.sum_comm
    _ ≤ ∑ k, ((b k)ᴴ * b k) () () * sSup {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
        s = ∑ i, (((q i)ᴴ * u) () ()) ^ 2} := Finset.sum_le_sum (fun k _ => p549_scale q (b k))
    _ = sSup {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
        s = ∑ i, (((q i)ᴴ * u) () ()) ^ 2} := by rw [← Finset.sum_mul, ← f2, htr, one_mul]

theorem p549_cont {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit (P * X + 1)) :
    ContinuousAt (fun Y : Matrix (Fin n) (Fin n) ℝ => (P * Y + 1)⁻¹) X := by
  have h1 : ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) (P * X + 1) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  have h2 : Continuous (fun Y : Matrix (Fin n) (Fin n) ℝ => P * Y + 1) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  exact ContinuousAt.comp (f := fun Y : Matrix (Fin n) (Fin n) ℝ => P * Y + 1) h1 h2.continuousAt

theorem p549_cont_term {n : ℕ} (z : Matrix (Fin n) Unit ℝ) (P X : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit (P * X + 1)) :
    ContinuousAt (fun Y : Matrix (Fin n) (Fin n) ℝ => term z P Y) X := by
  have hm : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      (zᴴ * (p.1 * p.2) * z) () ()) :=
    Continuous.matrix_elem ((continuous_const.matrix_mul
      (continuous_fst.matrix_mul continuous_snd)).matrix_mul continuous_const) () ()
  exact ContinuousAt.comp
    (g := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ => (zᴴ * (p.1 * p.2) * z) () ())
    (f := fun Y : Matrix (Fin n) (Fin n) ℝ => (Y, (P * Y + 1)⁻¹)) hm.continuousAt
    (continuousAt_id.prodMk (p549_cont P X h))

theorem p549_closed {n : ℕ} : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | domain X} := by
  have h0 : {X : Matrix (Fin n) (Fin n) ℝ | domain X}
      = ({X : Matrix (Fin n) (Fin n) ℝ | Xᴴ = X} ∩
          ⋂ x : Fin n → ℝ, {X : Matrix (Fin n) (Fin n) ℝ | 0 ≤ star x ⬝ᵥ (X *ᵥ x)}) ∩
        {X : Matrix (Fin n) (Fin n) ℝ | X.trace = 1} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, domain,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [h0]
  refine (IsClosed.inter (isClosed_eq ?_ continuous_id)
    (isClosed_iInter fun x => isClosed_le continuous_const ?_)).inter (isClosed_eq ?_ continuous_const)
  · exact continuous_id.matrix_conjTranspose
  · exact Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id continuous_const)
  · exact continuous_id.matrix_trace

theorem p549_entry {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : domain X) (i j : Fin n) :
    X i j ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hpsd, htr⟩ := hX
  obtain ⟨B, rfl⟩ := p549_exB X hpsd
  have ht := htr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial] at ht
  have hd : ∀ i, ∑ k, B k i * B k i ≤ 1 := by
    intro i
    rw [← ht]
    exact Finset.single_le_sum (f := fun j => ∑ k, B k j * B k j)
      (fun j _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : 0 ≤ ∑ k, ((B k i * B k i + B k j * B k j) / 2 - B k i * B k j) :=
    Finset.sum_nonneg fun k _ => by nlinarith [sq_nonneg (B k i - B k j)]
  have h2 : 0 ≤ ∑ k, ((B k i * B k i + B k j * B k j) / 2 + B k i * B k j) :=
    Finset.sum_nonneg fun k _ => by nlinarith [sq_nonneg (B k i + B k j)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at h1 h2
  rw [Set.mem_Icc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_trivial]
  constructor <;> linarith [hd i, hd j]

theorem p549_compact {n : ℕ} : IsCompact {X : Matrix (Fin n) (Fin n) ℝ | domain X} :=
  IsCompact.of_isClosed_subset (IsCompact.matrix (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) p549_closed
    (fun _ hX i j => p549_entry hX i j)

theorem p549_exists_max {n N : ℕ} (hn : 1 ≤ n) (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i, (P i).PosSemidef) :
    ∃ X, domain X ∧ ∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X := by
  have hd : ∀ i : Fin n, (0 : ℝ) ≤ (if i = (⟨0, hn⟩ : Fin n) then (1 : ℝ) else 0) := by
    intro i
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hne : ({X : Matrix (Fin n) (Fin n) ℝ | domain X}).Nonempty := by
    refine ⟨Matrix.diagonal (fun i : Fin n => if i = (⟨0, hn⟩ : Fin n) then (1 : ℝ) else 0),
      Matrix.posSemidef_diagonal_iff.mpr hd, ?_⟩
    rw [Matrix.trace_diagonal]
    exact Fintype.sum_ite_eq' (⟨0, hn⟩ : Fin n) (fun _ => (1 : ℝ))
  have hc : ContinuousOn (fun X : Matrix (Fin n) (Fin n) ℝ => ∑ i, term z (P i) X)
      {X : Matrix (Fin n) (Fin n) ℝ | domain X} := by
    intro X hX
    apply ContinuousAt.continuousWithinAt
    exact tendsto_finsetSum Finset.univ
      (fun i _ => p549_cont_term z (P i) X (p549_isUnit (hP i) hX.1))
  obtain ⟨X, hX, hmax⟩ := IsCompact.exists_isMaxOn p549_compact hne hc
  exact ⟨X, hX, fun Y hY => isMaxOn_iff.mp hmax Y hY⟩

theorem p549_seg {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : domain X) (hY : domain Y)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : domain (X + t • (Y - X)) := by
  have e : X + t • (Y - X) = (1 - t) • X + t • Y := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [e]
    exact Matrix.PosSemidef.add (Matrix.PosSemidef.smul hX.1 (sub_nonneg.mpr ht1))
      (Matrix.PosSemidef.smul hY.1 ht0.le)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hX.2, hY.2, sub_self, smul_zero, add_zero]

theorem p549_cont_seg {n : ℕ} (z a : Matrix (Fin n) Unit ℝ) {P X : Matrix (Fin n) (Fin n) ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit (P * X + 1)) :
    ContinuousAt (fun t : ℝ => (aᴴ * D * ((P * (X + t • D) + 1)⁻¹ * z)) () ()) 0 := by
  have hg : Continuous (fun W : Matrix (Fin n) (Fin n) ℝ => (aᴴ * D * (W * z)) () ()) :=
    Continuous.matrix_elem (continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const)) () ()
  have hf : ContinuousAt (fun t : ℝ => (P * (X + t • D) + 1)⁻¹) 0 :=
    ContinuousAt.comp_of_eq (g := fun Y : Matrix (Fin n) (Fin n) ℝ => (P * Y + 1)⁻¹)
      (f := fun t : ℝ => X + t • D) (p549_cont P X h)
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (by rw [zero_smul, add_zero])
  exact ContinuousAt.comp (g := fun W : Matrix (Fin n) (Fin n) ℝ => (aᴴ * D * (W * z)) () ())
    (f := fun t : ℝ => (P * (X + t • D) + 1)⁻¹) hg.continuousAt hf

theorem p549_first_order {n N : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i, (P i).PosSemidef)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : domain X) (hY : domain Y)
    (hmax : ∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) :
    ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * (Y - X) * ((P i * X + 1)⁻¹ * z)) () () ≤ 0 := by
  have hle : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * (Y - X) * ((P i * (X + t • (Y - X)) + 1)⁻¹ * z)) () () ≤ 0 := by
    intro t ht0 ht1
    have hd := p549_seg hX hY t ht0 ht1
    have h1 := hmax _ hd
    have e2 : (∑ i, term z (P i) (X + t • (Y - X))) - ∑ i, term z (P i) X
        = t * ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * (Y - X) *
            ((P i * (X + t • (Y - X)) + 1)⁻¹ * z)) () () := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [p549_resolvent (hP i) hX.1 hd.1 z, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul]
    by_contra hc
    have h3 := mul_pos ht0 (not_le.mp hc)
    linarith
  have hc : ContinuousAt (fun t : ℝ => ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * (Y - X) *
      ((P i * (X + t • (Y - X)) + 1)⁻¹ * z)) () ()) 0 :=
    tendsto_finsetSum Finset.univ
      (fun i _ => p549_cont_seg z ((P i * X + 1)⁻¹ * z) (Y - X) (p549_isUnit (hP i) hX.1))
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * (Y - X) * ((P i * (X + t • (Y - X)) + 1)⁻¹ * z)) () () ≤ 0 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht using hle t ht.1 ht.2
  have h0 := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev
  simp only [zero_smul, add_zero] at h0
  exact h0

theorem p549_weak {n N : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i, (P i).PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : domain X) (w : Fin N → Matrix (Fin n) Unit ℝ) :
    ∑ i, term z (P i) X ≤ dualVal z P w := by
  unfold dualVal
  have h1 : ∑ i, term z (P i) X ≤ ∑ i, ((w i)ᴴ * P i * w i) () () +
      ∑ i, ((z - P i * w i)ᴴ * X * (z - P i * w i)) () () := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => p549_weak_term (hP i) hX.1 z (w i)
  have h2 := p549_trace_le (fun i => z - P i * w i) hX.1 hX.2
  exact h1.trans (add_le_add le_rfl h2)

theorem p549_unit_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin n) Unit ℝ,
      ∀ j, u j () = if j = (⟨0, hn⟩ : Fin n) then (1 : ℝ) else 0 :=
    ⟨Matrix.of fun j _ => if j = (⟨0, hn⟩ : Fin n) then (1 : ℝ) else 0, fun _ => rfl⟩
  refine ⟨u, ?_⟩
  rw [p549_dot]
  have h : ∀ j : Fin n, u j () * u j () = if j = (⟨0, hn⟩ : Fin n) then (1 : ℝ) else 0 := by
    intro j
    rw [hu j]
    split_ifs
    · exact mul_one 1
    · exact mul_zero 0
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  exact Fintype.sum_ite_eq' (⟨0, hn⟩ : Fin n) (fun _ => (1 : ℝ))

theorem p549_sq {n : ℕ} (a u : Matrix (Fin n) Unit ℝ) :
    (aᴴ * (u * uᴴ) * a) () () = ((aᴴ * u) () ()) ^ 2 := by
  have h0 : aᴴ * (u * uᴴ) * a = (aᴴ * u) * (uᴴ * a) := by
    simp only [Matrix.mul_assoc]
  have h1 : uᴴ * a = aᴴ * u := by
    have h2 := p549_one (uᴴ * a)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
    exact h2.symm
  rw [h0, h1, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, pow_two]

theorem p549_dual_le {n N : ℕ} (hn : 1 ≤ n) (z : Matrix (Fin n) Unit ℝ)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i, (P i).PosSemidef)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : domain X)
    (hmax : ∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) :
    sSup {s : ℝ | ∃ u : Matrix (Fin n) Unit ℝ, (uᴴ * u) () () = 1 ∧
        s = ∑ i, ((((P i * X + 1)⁻¹ * z)ᴴ * u) () ()) ^ 2}
      ≤ ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * X * ((P i * X + 1)⁻¹ * z)) () () := by
  apply csSup_le
  · obtain ⟨u, hu⟩ := p549_unit_exists hn
    exact ⟨_, u, hu, rfl⟩
  · rintro s ⟨u, hu, rfl⟩
    have hY : domain (u * uᴴ) := by
      refine ⟨Matrix.posSemidef_self_mul_conjTranspose u, ?_⟩
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Finset.sum_singleton]
      exact hu
    have h1 := p549_first_order z P hP hX hY hmax
    have e : ∀ i, (((P i * X + 1)⁻¹ * z)ᴴ * (u * uᴴ - X) * ((P i * X + 1)⁻¹ * z)) () ()
        = ((((P i * X + 1)⁻¹ * z)ᴴ * u) () ()) ^ 2
          - (((P i * X + 1)⁻¹ * z)ᴴ * X * ((P i * X + 1)⁻¹ * z)) () () := by
      intro i
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, p549_sq]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib] at h1
    linarith

theorem p549_strong : ∀ (n N : ℕ) (z : Matrix (Fin n) Unit ℝ) (P : Fin N → Matrix (Fin n) (Fin n) ℝ),
    1 ≤ n → (∀ i, (P i).PosSemidef) →
    ∃ X, domain X ∧ (∀ Y, domain Y → (∑ i, term z (P i) Y) ≤ ∑ i, term z (P i) X) ∧
      IsLeast (Set.range (dualVal z P)) (∑ i, term z (P i) X) := by
  intro n N z P hn hP
  obtain ⟨X, hX, hmax⟩ := p549_exists_max hn z P hP
  refine ⟨X, hX, hmax, ⟨fun i => X * ((P i * X + 1)⁻¹ * z), le_antisymm ?_ (p549_weak z P hP hX _)⟩, ?_⟩
  · unfold dualVal
    have hq : ∀ i, z - P i * (X * ((P i * X + 1)⁻¹ * z)) = (P i * X + 1)⁻¹ * z := by
      intro i
      exact sub_eq_of_eq_add' (p549_Ur (p549_isUnit (hP i) hX.1) z).symm
    simp only [hq]
    have hF : ∑ i, term z (P i) X
        = ∑ i, ((X * ((P i * X + 1)⁻¹ * z))ᴴ * P i * (X * ((P i * X + 1)⁻¹ * z))) () ()
          + ∑ i, (((P i * X + 1)⁻¹ * z)ᴴ * X * ((P i * X + 1)⁻¹ * z)) () () := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => p549_term_split (hP i) hX.1 z
    rw [hF]
    exact add_le_add le_rfl (p549_dual_le hn z P hP hX hmax)
  · rintro _ ⟨w, rfl⟩
    exact p549_weak z P hP hX w

end Mo471487Corrected

open OMA.S_mo_471487 Mo471487Corrected Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_471487.main := by
  exact ⟨p549_old, p549_strong⟩
