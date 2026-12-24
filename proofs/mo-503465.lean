import OMAStatements.S_mo_503465

import Mathlib

/-!
# MathOverflow 503465 with the dual representation in the second summand: an irrational eigenvalue exists

Notation: n = |G|, h = |H|, j = n/h, B = Σ_{x ∈ H} r(x), K = Σ_g r(g) ⊗ r(g⁻¹)ᵀ.
1. Schur relation from the hypotheses alone: by unitarity K is Hermitian, K² = n·K, and the character-norm
   hypothesis gives tr K = n, so Z = d·K - n·e·eᵀ (e = vec 1) has tr(Z·Zᴴ) = 0 and K = (n/d)·e·eᵀ (`p308_schur`).
   Hence Σ_g r(g)·X·r(g⁻¹) = (n/d)·tr(X)·1 (`p308_avg`) and, as d > 1, Σ_g r(g) = 0 (`p308_sum_zero`); both sums
   over G ∖ H equal -B (`p308_A_eq`, `p308_A_inv_eq`).
2. B is Hermitian with B² = h·B (`p308_B_sq`), so tr B = h·m with m a natural number, and 1 ≤ m ≤ d - 1 because B
   is not scalar (`p308_m_exists`). A Bessel-type inequality gives h + d·h·m ≤ n (`p308_bessel`).
3. For X commuting with r(H): T(X) = -B·X - X·B + (n/d)·tr(X)·1 - h·X (`p308_T_apply`). So X = (λ + 3h)·1 - 2B is an
   eigenvector for λ = ((n - 4h) + w)/2, where w² = (n + 2h)² - 8·(n/d)·h·m; X ≠ 0 since B is not scalar
   (`p308_core`).
4. If λ were rational, d·((j+2)²·d - 8·j·m) would be a perfect square; with 1 ≤ m < d < j this is impossible
   (`p308_dio`).
The hypotheses that G is non-abelian and that H is not normal are not used.
-/

namespace Mo503465Corrected
open OMA.S_mo_503465

-- ===== Module A: generic matrix facts =====

theorem p308_tr_mul_conjT {ι : Type} [Fintype ι] (Z : Matrix ι ι ℂ) :
    (Z * Z.conjTranspose).trace = ((∑ i, ∑ j, Complex.normSq (Z i j) : ℝ) : ℂ) := by
  show ∑ i, (Z * Z.conjTranspose) i i = ((∑ i, ∑ j, Complex.normSq (Z i j) : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply]
  exact Complex.mul_conj (Z i j)

theorem p308_eq_zero_of_tr {ι : Type} [Fintype ι] (Z : Matrix ι ι ℂ)
    (h : (Z * Z.conjTranspose).trace = 0) : Z = 0 := by
  rw [p308_tr_mul_conjT] at h
  have h' : (∑ i, ∑ j, Complex.normSq (Z i j)) = 0 := by exact_mod_cast h
  have h1 : ∀ i ∈ (Finset.univ : Finset ι), (∑ j, Complex.normSq (Z i j)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (Z i j)))).1 h'
  ext i j
  have h2 : ∀ j ∈ (Finset.univ : Finset ι), Complex.normSq (Z i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Complex.normSq_nonneg (Z i j))).1 (h1 i (Finset.mem_univ i))
  exact Complex.normSq_eq_zero.1 (h2 j (Finset.mem_univ j))

theorem p308_idem_trace {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (hP : P * P = P) :
    ∃ m : ℕ, P.trace = (m : ℂ) := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    show Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  rw [← Matrix.trace_toLin'_eq P]
  exact (LinearMap.IsIdempotentElem.isProj_range _ he).trace

theorem p308_idem_compl {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP, sub_self,
    sub_zero]

theorem p308_kron_mulVec {d : ℕ} (M N X : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.kronecker M N).mulVec (fun p : Fin d × Fin d => X p.1 p.2) =
      fun p : Fin d × Fin d => (M * X * N.transpose) p.1 p.2 := by
  funext p
  obtain ⟨i, k⟩ := p
  show ∑ q : Fin d × Fin d, M i q.1 * N k q.2 * X q.1 q.2 =
    ∑ l : Fin d, (∑ j : Fin d, M i j * X j l) * N k l
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  show M i j * N k l * X j l = M i j * X j l * N k l
  ring

theorem p308_proj_aux {ι : Type} [Fintype ι] (K J : Matrix ι ι ℂ) (n d : ℂ)
    (hKh : K.conjTranspose = K) (hJh : J.conjTranspose = J)
    (hn : star n = n) (hd : star d = d)
    (hKK : (K * K).trace = n * n) (hKJ : (K * J).trace = n * d)
    (hJJ : (J * J).trace = d * d) : d • K = n • J := by
  have hZh : (d • K - n • J).conjTranspose = d • K - n • J := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hKh, hJh,
      hd, hn]
  have hJK : (J * K).trace = n * d := by rw [Matrix.trace_mul_comm, hKJ]
  have hZZ : ((d • K - n • J) * (d • K - n • J)).trace = 0 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, hKK, hKJ, hJK, hJJ]
    ring
  have hZ0 : d • K - n • J = 0 :=
    p308_eq_zero_of_tr (d • K - n • J) (by rw [hZh]; exact hZZ)
  exact sub_eq_zero.1 hZ0

theorem p308_eigen_matrix {d : ℕ} (B X : Matrix (Fin d) (Fin d) ℂ) (n' h' c t lam : ℂ)
    (hX : X = (lam + 3 * h') • (1 : Matrix (Fin d) (Fin d) ℂ) + (-2 : ℂ) • B)
    (hBB : B * B = h' • B) (htr : B.trace = t) (hc : c * (d : ℂ) = n')
    (hquad : lam ^ 2 + (4 * h' - n') * lam + 3 * h' ^ 2 - 3 * h' * n' + 2 * c * t = 0) :
    (-B) * X + X * (-B) + ((c * X.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) - h' • X) =
      lam • X := by
  subst hX
  have hBX : B * ((lam + 3 * h') • (1 : Matrix (Fin d) (Fin d) ℂ) + (-2 : ℂ) • B) =
      (lam + 3 * h' + (-2) * h') • B := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hBB, smul_smul,
      ← add_smul]
  have hXB : ((lam + 3 * h') • (1 : Matrix (Fin d) (Fin d) ℂ) + (-2 : ℂ) • B) * B =
      (lam + 3 * h' + (-2) * h') • B := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hBB, smul_smul,
      ← add_smul]
  have htrX : ((lam + 3 * h') • (1 : Matrix (Fin d) (Fin d) ℂ) + (-2 : ℂ) • B).trace =
      (lam + 3 * h') * (d : ℂ) + (-2) * t := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, htr, smul_eq_mul, smul_eq_mul]
  rw [Matrix.neg_mul, Matrix.mul_neg, hBX, hXB, htrX]
  ext i k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination ((1 : Matrix (Fin d) (Fin d) ℂ) i k * (lam + 3 * h')) * hc -
    (1 : Matrix (Fin d) (Fin d) ℂ) i k * hquad

-- ===== Module D: the Diophantine step =====

theorem p308_dio (d m j a : ℤ) (hm : 1 ≤ m) (hmd : m + 1 ≤ d) (hj : d + 1 ≤ j)
    (h : a * a = d * ((j + 2) ^ 2 * d - 8 * j * m)) : False := by
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℤ, 0 ≤ b ∧ b * b = d * ((j + 2) ^ 2 * d - 8 * j * m) :=
    ⟨|a|, abs_nonneg a, by rw [abs_mul_abs_self]; exact h⟩
  have hd0 : 0 < d := by linarith
  have hj0 : 0 < j := by linarith
  have hm0 : 0 < m := by linarith
  have hdj : 0 < d * j := mul_pos hd0 hj0
  have hdjm : 0 < d * j * m := mul_pos hdj hm0
  have hb1 : b < d * (j + 2) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : d * (j + 2) * (d * (j + 2)) ≤ b * b :=
      mul_self_le_mul_self (mul_nonneg hd0.le (by linarith)) hcon
    linarith
  have hb2 : d * (j - 2) < b := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : b * b ≤ d * (j - 2) * (d * (j - 2)) := mul_self_le_mul_self hb0 hcon
    have h2 : 0 < d * j * (d - m) := mul_pos hdj (by linarith)
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = d * (j + 2) - b := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu4 : u < 4 * d := by rw [hu]; linarith
  have hkey : 2 * (d * j) * (4 * m - u) = u * (4 * d - u) := by
    rw [hu]; linear_combination hb
  have hw : 0 < 4 * m - u := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 ≤ 2 * (d * j) * (u - 4 * m) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < u * (4 * d - u) := mul_pos hu0 (by linarith)
    linarith
  have hle : 2 * (d * j) * (4 * m - u) ≤ 4 * d * d := by
    have h1 : 0 ≤ (2 * d - u) ^ 2 := sq_nonneg _
    linarith
  have hw2 : 4 * m - u < 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 ≤ d * j * (4 * m - u - 2) := mul_nonneg hdj.le (by linarith)
    have h2 : 0 ≤ d * (j - d - 1) := mul_nonneg hd0.le (by linarith)
    linarith
  have hu1 : u = 4 * m - 1 := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = d * j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = m * d := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = m * m := ⟨_, rfl⟩
  have hk2 : 2 * A = 16 * B - 16 * C + 8 * m - 4 * d - 1 := by
    rw [hA, hB, hC]
    rw [hu1] at hkey
    linear_combination hkey
  omega

-- ===== Module C: Schur relation from the character norm =====

theorem p308_conjT {G : Type} [Group G] {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j)) (g : G) :
    (r g).conjTranspose = r g⁻¹ := by
  ext i j
  rw [Matrix.conjTranspose_apply, hU g j i]

noncomputable def p308_R {G : Type} [Group G] {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) ℂ)
    (g : G) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.kroneckerMap (fun a b => a * b) (r g) (r g⁻¹).transpose

noncomputable def p308_K {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ g, p308_R r g

noncomputable def p308_e (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => (1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2

noncomputable def p308_J (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (p308_e d) (p308_e d)

theorem p308_R_mul {G : Type} [Group G] {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) ℂ)
    (g g' : G) : p308_R r (g * g') = p308_R r g * p308_R r g' := by
  unfold p308_R
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← map_mul r g g',
    ← map_mul r g'⁻¹ g⁻¹, mul_inv_rev]

theorem p308_R_conj {G : Type} [Group G] {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) ℂ)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j)) (g : G) :
    (p308_R r g).conjTranspose = p308_R r g⁻¹ := by
  ext p q
  obtain ⟨i, k⟩ := p
  obtain ⟨a, b⟩ := q
  show star (r g a i * r g⁻¹ k b) = r g⁻¹ i a * r g⁻¹⁻¹ b k
  rw [star_mul', hU g a i, hU g⁻¹ k b]

theorem p308_K_left {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (x : G) : p308_R r x * p308_K r = p308_K r := by
  unfold p308_K
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun g => (p308_R_mul r x g).symm)

theorem p308_K_sq {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) :
    p308_K r * p308_K r = (Fintype.card G : ℂ) • p308_K r := by
  calc p308_K r * p308_K r = (∑ g, p308_R r g) * p308_K r := rfl
    _ = ∑ g, p308_R r g * p308_K r := Finset.sum_mul _ _ _
    _ = ∑ _g : G, p308_K r := Finset.sum_congr rfl (fun g _ => p308_K_left r g)
    _ = (Fintype.card G : ℂ) • p308_K r := by
        rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℂ]

theorem p308_K_herm {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hU : ∀ g i j, r g⁻¹ j i = star (r g i j)) :
    (p308_K r).conjTranspose = p308_K r := by
  unfold p308_K
  rw [Matrix.conjTranspose_sum]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => p308_R_conj r hU g)

theorem p308_K_trace {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hχ : characterNorm r = (Fintype.card G : ℂ)) :
    (p308_K r).trace = (Fintype.card G : ℂ) := by
  rw [← hχ]
  unfold p308_K characterNorm
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold p308_R
  rw [Matrix.trace_kronecker, Matrix.trace_transpose]

theorem p308_R_mulVec {G : Type} [Group G] {d : ℕ} (r : G →* Matrix (Fin d) (Fin d) ℂ)
    (g : G) (X : Matrix (Fin d) (Fin d) ℂ) :
    (p308_R r g).mulVec (fun p : Fin d × Fin d => X p.1 p.2) =
      fun p : Fin d × Fin d => (r g * X * r g⁻¹) p.1 p.2 := by
  have h := p308_kron_mulVec (r g) (r g⁻¹).transpose X
  rw [Matrix.transpose_transpose] at h
  exact h

theorem p308_K_mulVec {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (p308_K r).mulVec (fun p : Fin d × Fin d => X p.1 p.2) =
      fun p : Fin d × Fin d => (∑ g, r g * X * r g⁻¹) p.1 p.2 := by
  unfold p308_K
  rw [Matrix.sum_mulVec]
  funext p
  simp only [Finset.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun g _ => congr_fun (p308_R_mulVec r g X) p)

theorem p308_K_e {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) :
    (p308_K r).mulVec (p308_e d) = (Fintype.card G : ℂ) • p308_e d := by
  have h := p308_K_mulVec r (1 : Matrix (Fin d) (Fin d) ℂ)
  have h2 : (∑ g, r g * (1 : Matrix (Fin d) (Fin d) ℂ) * r g⁻¹) =
      (Fintype.card G : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    calc (∑ g, r g * (1 : Matrix (Fin d) (Fin d) ℂ) * r g⁻¹)
        = ∑ _g : G, (1 : Matrix (Fin d) (Fin d) ℂ) :=
          Finset.sum_congr rfl (fun g _ => by
            rw [Matrix.mul_one, ← map_mul r g g⁻¹, mul_inv_cancel, map_one])
      _ = (Fintype.card G : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℂ]
  rw [h2] at h
  exact h

theorem p308_e_dot_e (d : ℕ) : dotProduct (p308_e d) (p308_e d) = (d : ℂ) := by
  calc dotProduct (p308_e d) (p308_e d)
      = ∑ i : Fin d, ∑ k : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℂ) i k * (1 : Matrix (Fin d) (Fin d) ℂ) i k :=
        Fintype.sum_prod_type (fun p : Fin d × Fin d => p308_e d p * p308_e d p)
    _ = ∑ _i : Fin d, (1 : ℂ) := Finset.sum_congr rfl (fun i _ => by
        have h0 : ∀ k : Fin d, k ≠ i →
            (1 : Matrix (Fin d) (Fin d) ℂ) i k * (1 : Matrix (Fin d) (Fin d) ℂ) i k = 0 :=
          fun k hk => by rw [Matrix.one_apply_ne (Ne.symm hk), mul_zero]
        rw [Fintype.sum_eq_single i h0, Matrix.one_apply_eq, mul_one])
    _ = (d : ℂ) := by simp

theorem p308_e_dot_vec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    dotProduct (p308_e d) (fun p : Fin d × Fin d => X p.1 p.2) = X.trace := by
  calc dotProduct (p308_e d) (fun p : Fin d × Fin d => X p.1 p.2)
      = ∑ i : Fin d, ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i k * X i k :=
        Fintype.sum_prod_type (fun p : Fin d × Fin d => p308_e d p * X p.1 p.2)
    _ = ∑ i : Fin d, X i i := Finset.sum_congr rfl (fun i _ => by
        have h0 : ∀ k : Fin d, k ≠ i → (1 : Matrix (Fin d) (Fin d) ℂ) i k * X i k = 0 :=
          fun k hk => by rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul]
        rw [Fintype.sum_eq_single i h0, Matrix.one_apply_eq, one_mul])
    _ = X.trace := rfl

theorem p308_J_mulVec {d : ℕ} (v : Fin d × Fin d → ℂ) :
    (p308_J d).mulVec v = (dotProduct (p308_e d) v) • p308_e d := by
  funext p
  show ∑ q, p308_e d p * p308_e d q * v q = (∑ q, p308_e d q * v q) * p308_e d p
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun q _ => by ring)

theorem p308_J_herm (d : ℕ) : (p308_J d).conjTranspose = p308_J d := by
  have he : ∀ s : Fin d × Fin d, star (p308_e d s) = p308_e d s := by
    intro s
    show star ((1 : Matrix (Fin d) (Fin d) ℂ) s.1 s.2) = (1 : Matrix (Fin d) (Fin d) ℂ) s.1 s.2
    by_cases hs : s.1 = s.2
    · rw [hs, Matrix.one_apply_eq, star_one]
    · rw [Matrix.one_apply_ne hs, star_zero]
  ext p q
  show star (p308_e d q * p308_e d p) = p308_e d p * p308_e d q
  rw [star_mul', he q, he p, mul_comm]

theorem p308_schur0 {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) :
    (d : ℂ) • p308_K r = (Fintype.card G : ℂ) • p308_J d := by
  refine p308_proj_aux (p308_K r) (p308_J d) (Fintype.card G : ℂ) (d : ℂ) (p308_K_herm r hU)
    (p308_J_herm d) (star_natCast _) (star_natCast _) ?_ ?_ ?_
  · rw [p308_K_sq r, Matrix.trace_smul, p308_K_trace r hχ, smul_eq_mul]
  · unfold p308_J
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, p308_K_e r, smul_dotProduct,
      p308_e_dot_e, smul_eq_mul]
  · unfold p308_J
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, p308_e_dot_e,
      smul_eq_mul]

theorem p308_schur {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 1 < d)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) :
    p308_K r = ((Fintype.card G : ℂ) / (d : ℂ)) • p308_J d := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h := p308_schur0 r hU hχ
  calc p308_K r = (d : ℂ)⁻¹ • ((d : ℂ) • p308_K r) := by
        rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    _ = (d : ℂ)⁻¹ • ((Fintype.card G : ℂ) • p308_J d) := by rw [h]
    _ = ((Fintype.card G : ℂ) / (d : ℂ)) • p308_J d := by rw [smul_smul, div_eq_inv_mul]

theorem p308_entry {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 1 < d)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) (i a b k : Fin d) :
    ∑ g, r g i a * r g⁻¹ b k = ((Fintype.card G : ℂ) / (d : ℂ)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) i k * (1 : Matrix (Fin d) (Fin d) ℂ) a b) := by
  have h := congr_fun (congr_fun (p308_schur r hd hU hχ) (i, k)) (a, b)
  have hL : p308_K r (i, k) (a, b) = ∑ g, r g i a * r g⁻¹ b k :=
    (Matrix.sum_apply (i, k) (a, b) Finset.univ (fun g => p308_R r g)).trans rfl
  exact hL.symm.trans h

theorem p308_avg {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 1 < d)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ g, r g * X * r g⁻¹ =
      (((Fintype.card G : ℂ) / (d : ℂ)) * X.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 := p308_K_mulVec r X
  rw [p308_schur r hd hU hχ, Matrix.smul_mulVec, p308_J_mulVec, p308_e_dot_vec] at h1
  ext i k
  refine (congr_fun h1 (i, k)).symm.trans ?_
  show ((Fintype.card G : ℂ) / (d : ℂ)) * (X.trace * (1 : Matrix (Fin d) (Fin d) ℂ) i k) =
    (((Fintype.card G : ℂ) / (d : ℂ)) * X.trace) * (1 : Matrix (Fin d) (Fin d) ℂ) i k
  ring

theorem p308_sum_zero {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 1 < d)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) : ∑ g, r g = 0 := by
  have hn0 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hl : ∀ x : G, r x * (∑ g, r g) = ∑ g, r g := fun x => by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun g => (map_mul r x g).symm)
  have hr : ∀ x : G, (∑ g, r g) * r x = ∑ g, r g := fun x => by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun g => (map_mul r g x).symm)
  have h1 : ∑ g, r g * (∑ g', r g') * r g⁻¹ = (Fintype.card G : ℂ) • ∑ g, r g := by
    calc ∑ g, r g * (∑ g', r g') * r g⁻¹ = ∑ _g : G, ∑ g', r g' :=
          Finset.sum_congr rfl (fun g _ => by rw [hl g, hr g⁻¹])
      _ = (Fintype.card G : ℂ) • ∑ g, r g := by
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℂ]
  have h2 := p308_avg r hd hU hχ (∑ g, r g)
  rw [h1] at h2
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∑ g, r g = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine ⟨(Fintype.card G : ℂ)⁻¹ * (((Fintype.card G : ℂ) / (d : ℂ)) * (∑ g, r g).trace), ?_⟩
    rw [← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  by_contra hne
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [hc, h0, zero_smul])
  have hone : ∀ x : G, r x = 1 := fun x => by
    have h4 := hl x
    rw [hc, Matrix.mul_smul, Matrix.mul_one] at h4
    calc r x = c⁻¹ • (c • r x) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • (c • (1 : Matrix (Fin d) (Fin d) ℂ)) := by rw [h4]
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have h5 : characterNorm r = (Fintype.card G : ℂ) * ((d : ℂ) * (d : ℂ)) := by
    unfold characterNorm
    simp only [hone, Matrix.trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hχ] at h5
  have h6 : (Fintype.card G : ℂ) * 1 = (Fintype.card G : ℂ) * ((d : ℂ) * (d : ℂ)) := by
    rw [mul_one]; exact h5
  have h7 : (1 : ℂ) = (d : ℂ) * (d : ℂ) := mul_left_cancel₀ hn0 h6
  have h8 : 1 = d * d := by exact_mod_cast h7
  have h9 : 2 * 2 ≤ d * d := Nat.mul_le_mul hd hd
  linarith

theorem p308_inversion {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 1 < d)
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ g, (r g * X).trace • r g⁻¹ = ((Fintype.card G : ℂ) / (d : ℂ)) • X := by
  ext b k
  rw [Matrix.sum_apply]
  show ∑ g, (∑ i, ∑ a, r g i a * X a i) * r g⁻¹ b k = ((Fintype.card G : ℂ) / (d : ℂ)) * X b k
  have hk : ∀ i : Fin d, i ≠ k → ∑ a, X a i * (((Fintype.card G : ℂ) / (d : ℂ)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) i k * (1 : Matrix (Fin d) (Fin d) ℂ) a b)) = 0 :=
    fun i hi => Finset.sum_eq_zero (fun a _ => by
      rw [Matrix.one_apply_ne hi, zero_mul, mul_zero, mul_zero])
  have hb : ∀ a : Fin d, a ≠ b → X a k * (((Fintype.card G : ℂ) / (d : ℂ)) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) k k * (1 : Matrix (Fin d) (Fin d) ℂ) a b)) = 0 :=
    fun a ha => by rw [Matrix.one_apply_ne ha, mul_zero, mul_zero, mul_zero]
  calc ∑ g, (∑ i, ∑ a, r g i a * X a i) * r g⁻¹ b k
      = ∑ g, ∑ i, ∑ a, X a i * (r g i a * r g⁻¹ b k) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = ∑ i, ∑ a, X a i * ∑ g, r g i a * r g⁻¹ b k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ a, X a i * (((Fintype.card G : ℂ) / (d : ℂ)) *
          ((1 : Matrix (Fin d) (Fin d) ℂ) i k * (1 : Matrix (Fin d) (Fin d) ℂ) a b)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        rw [p308_entry r hd hU hχ i a b k]
    _ = ((Fintype.card G : ℂ) / (d : ℂ)) * X b k := by
        rw [Fintype.sum_eq_single k hk, Fintype.sum_eq_single b hb, Matrix.one_apply_eq,
          Matrix.one_apply_eq]
        ring

-- ===== Module B: the subgroup sum =====

noncomputable def p308_B {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)] :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ x ∈ Finset.univ.filter (fun g => g ∈ H), r x

def p308_h {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (fun g => g ∈ H)] : ℕ :=
  (Finset.univ.filter (fun g => g ∈ H)).card

theorem p308_h_pos {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (fun g => g ∈ H)] : 0 < p308_h H := by
  unfold p308_h
  exact Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, H.one_mem⟩⟩

theorem p308_lagrange {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (fun g => g ∈ H)] : p308_h H * H.index = Fintype.card G := by
  have h1 : Nat.card H = p308_h H :=
    Nat.subtype_card (p := fun g => g ∈ H) (Finset.univ.filter (fun g => g ∈ H))
      (fun x => by simp)
  rw [← h1, ← Nat.card_eq_fintype_card]
  exact H.card_mul_index

theorem p308_B_eq {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)] :
    p308_B r H = ∑ g, if g ∈ H then r g else 0 :=
  Finset.sum_filter _ _

theorem p308_B_left {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (x : G) (hx : x ∈ H) : r x * p308_B r H = p308_B r H := by
  rw [p308_B_eq, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun g => ?_)
  show r x * (if g ∈ H then r g else 0) = if x * g ∈ H then r (x * g) else 0
  by_cases hg : g ∈ H
  · rw [if_pos hg, if_pos (H.mul_mem hx hg), map_mul]
  · rw [if_neg hg, if_neg (fun h => hg ((mul_mem_cancel_left hx).1 h)), Matrix.mul_zero]

theorem p308_B_right {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (x : G) (hx : x ∈ H) : p308_B r H * r x = p308_B r H := by
  rw [p308_B_eq, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun g => ?_)
  show (if g ∈ H then r g else 0) * r x = if g * x ∈ H then r (g * x) else 0
  by_cases hg : g ∈ H
  · rw [if_pos hg, if_pos (H.mul_mem hg hx), map_mul]
  · rw [if_neg hg, if_neg (fun h => hg ((mul_mem_cancel_right hx).1 h)), Matrix.zero_mul]

theorem p308_B_herm {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j)) :
    (p308_B r H).conjTranspose = p308_B r H := by
  rw [p308_B_eq, Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => ?_)
  show (if g ∈ H then r g else 0).conjTranspose = if g⁻¹ ∈ H then r g⁻¹ else 0
  by_cases hg : g ∈ H
  · rw [if_pos hg, if_pos (H.inv_mem hg), p308_conjT r hU g]
  · rw [if_neg hg, if_neg (fun h => hg (inv_mem_iff.1 h)), Matrix.conjTranspose_zero]

theorem p308_B_sq {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)] :
    p308_B r H * p308_B r H = (p308_h H : ℂ) • p308_B r H := by
  calc p308_B r H * p308_B r H
      = (∑ x ∈ Finset.univ.filter (fun g => g ∈ H), r x) * p308_B r H := rfl
    _ = ∑ x ∈ Finset.univ.filter (fun g => g ∈ H), r x * p308_B r H := Finset.sum_mul _ _ _
    _ = ∑ _x ∈ Finset.univ.filter (fun g => g ∈ H), p308_B r H :=
        Finset.sum_congr rfl (fun x hx => p308_B_left r H x (Finset.mem_filter.1 hx).2)
    _ = (p308_h H : ℂ) • p308_B r H := by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ]
        rfl

theorem p308_A_eq {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (hsum0 : ∑ g, r g = 0) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∉ H), r g = - p308_B r H := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => g ∈ H) (fun g => r g)
  rw [hsum0] at h
  exact eq_neg_of_add_eq_zero_right h

theorem p308_A_inv_eq {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j)) (hsum0 : ∑ g, r g = 0) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∉ H), r g⁻¹ = - p308_B r H := by
  calc ∑ g ∈ Finset.univ.filter (fun g => g ∉ H), r g⁻¹
      = ∑ g ∈ Finset.univ.filter (fun g => g ∉ H), (r g).conjTranspose :=
        Finset.sum_congr rfl (fun g _ => (p308_conjT r hU g).symm)
    _ = (∑ g ∈ Finset.univ.filter (fun g => g ∉ H), r g).conjTranspose :=
        (Matrix.conjTranspose_sum _ _).symm
    _ = (- p308_B r H).conjTranspose := by rw [p308_A_eq r H hsum0]
    _ = - p308_B r H := by rw [Matrix.conjTranspose_neg, p308_B_herm r H hU]

-- ===== Module M: the trace of the subgroup sum is h * m with 1 <= m <= d - 1 =====

theorem p308_m_exists {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hne : ∀ z : ℂ, p308_B r H ≠ z • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ∃ m : ℕ, (p308_B r H).trace = (p308_h H : ℂ) * (m : ℂ) ∧ 1 ≤ m ∧ m + 1 ≤ d := by
  have hh0 : (p308_h H : ℂ) ≠ 0 := by exact_mod_cast (p308_h_pos H).ne'
  have hBB := p308_B_sq r H
  have hBh := p308_B_herm r H hU
  have hPP : ((p308_h H : ℂ)⁻¹ • p308_B r H) * ((p308_h H : ℂ)⁻¹ • p308_B r H) =
      (p308_h H : ℂ)⁻¹ • p308_B r H := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hBB, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hh0, mul_one]
  obtain ⟨m, hm⟩ := p308_idem_trace _ hPP
  obtain ⟨m', hm'⟩ := p308_idem_trace _ (p308_idem_compl _ hPP)
  rw [Matrix.trace_smul, smul_eq_mul] at hm
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul,
    hm] at hm'
  have htr : (p308_B r H).trace = (p308_h H : ℂ) * (m : ℂ) := by
    rw [← hm, ← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
  have hsum : m + m' = d := by
    have h1 : (m : ℂ) + (m' : ℂ) = (d : ℂ) := by rw [← hm']; ring
    exact_mod_cast h1
  refine ⟨m, htr, ?_, ?_⟩
  · by_contra hcon
    have hm0 : m = 0 := by omega
    have hz : p308_B r H = 0 := p308_eq_zero_of_tr _ (by
      rw [hBh, hBB, Matrix.trace_smul, htr, hm0, Nat.cast_zero, mul_zero, smul_zero])
    exact hne 0 (by rw [hz, zero_smul])
  · by_contra hcon
    have hmd : m = d := by omega
    have hsh : star (p308_h H : ℂ) = (p308_h H : ℂ) := star_natCast _
    have hz : (p308_h H : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - p308_B r H = 0 :=
      p308_eq_zero_of_tr _ (by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hsh,
          hBh]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hBB, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_one, Fintype.card_fin, smul_eq_mul, htr, hmd]
        ring)
    exact hne (p308_h H : ℂ) (sub_eq_zero.1 hz).symm

-- ===== Module E: Bessel inequality  h + d * (h * m) <= n =====

theorem p308_conj_ite (p : Prop) [Decidable p] :
    (starRingEnd ℂ) (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem p308_expand {G : Type} [Fintype G] (ind ψ ψ' : G → ℂ) (α c0 e s1 s2 s3 : ℂ)
    (h_ii : ∑ g, ind g * ind g = s1) (h_i : ∑ g, ind g = s1)
    (h_ip : ∑ g, ind g * ψ' g = s2) (h_pi : ∑ g, ψ g * ind g = s2)
    (h_p : ∑ g, ψ g = 0) (h_p' : ∑ g, ψ' g = 0) (h_pp : ∑ g, ψ g * ψ' g = s3) :
    ∑ g, (α * ind g - c0 - e * ψ g) * (α * ind g - c0 - e * ψ' g) =
      α ^ 2 * s1 - 2 * α * c0 * s1 - 2 * α * e * s2 + (Fintype.card G : ℂ) * c0 ^ 2 +
        e ^ 2 * s3 := by
  have hpt : ∀ g, (α * ind g - c0 - e * ψ g) * (α * ind g - c0 - e * ψ' g) =
      α ^ 2 * (ind g * ind g) - 2 * α * c0 * ind g - α * e * (ind g * ψ' g) -
        α * e * (ψ g * ind g) + c0 * e * ψ' g + c0 * e * ψ g + e ^ 2 * (ψ g * ψ' g) +
        c0 ^ 2 := fun g => by ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_ii, h_i, h_ip, h_pi, h_p, h_p', h_pp]
  ring

theorem p308_bessel_abs {G : Type} [Fintype G] (ind ψ ψ' : G → ℂ) (α c0 e s1 s2 s3 : ℂ)
    (hstar : ∀ g, (starRingEnd ℂ) (α * ind g - c0 - e * ψ g) = α * ind g - c0 - e * ψ' g)
    (h_ii : ∑ g, ind g * ind g = s1) (h_i : ∑ g, ind g = s1)
    (h_ip : ∑ g, ind g * ψ' g = s2) (h_pi : ∑ g, ψ g * ind g = s2)
    (h_p : ∑ g, ψ g = 0) (h_p' : ∑ g, ψ' g = 0) (h_pp : ∑ g, ψ g * ψ' g = s3) :
    ∃ R0 : ℝ, 0 ≤ R0 ∧ (R0 : ℂ) =
      α ^ 2 * s1 - 2 * α * c0 * s1 - 2 * α * e * s2 + (Fintype.card G : ℂ) * c0 ^ 2 +
        e ^ 2 * s3 := by
  refine ⟨∑ g, Complex.normSq (α * ind g - c0 - e * ψ g),
    Finset.sum_nonneg (fun g _ => Complex.normSq_nonneg _), ?_⟩
  rw [← p308_expand ind ψ ψ' α c0 e s1 s2 s3 h_ii h_i h_ip h_pi h_p h_p' h_pp,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Complex.mul_conj, hstar g]

theorem p308_bessel {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (hd : 1 < d) (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ)) (m : ℕ)
    (htr : (p308_B r H).trace = (p308_h H : ℂ) * (m : ℂ)) :
    p308_h H + d * (p308_h H * m) ≤ Fintype.card G := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hBh := p308_B_herm r H hU
  have hBB := p308_B_sq r H
  have hsum0 := p308_sum_zero r hd hU hχ
  have hinv := p308_inversion r hd hU hχ (p308_B r H)
  have h_i : ∑ g : G, (if g ∈ H then (1 : ℂ) else 0) = (p308_h H : ℂ) := by
    rw [Finset.sum_boole]
    rfl
  have h_ii : ∑ g : G, (if g ∈ H then (1 : ℂ) else 0) * (if g ∈ H then (1 : ℂ) else 0) =
      (p308_h H : ℂ) := by
    rw [← h_i]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ H
    · rw [if_pos hg, mul_one]
    · rw [if_neg hg, mul_zero]
  have h_pi : ∑ g : G, (r g * p308_B r H).trace * (if g ∈ H then (1 : ℂ) else 0) =
      (p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ)) := by
    calc ∑ g : G, (r g * p308_B r H).trace * (if g ∈ H then (1 : ℂ) else 0)
        = ∑ g : G, (if g ∈ H then (1 : ℂ) else 0) * ((p308_h H : ℂ) * (m : ℂ)) :=
          Finset.sum_congr rfl (fun g _ => by
            by_cases hg : g ∈ H
            · rw [if_pos hg, p308_B_left r H g hg, htr, mul_one, one_mul]
            · rw [if_neg hg, mul_zero, zero_mul])
      _ = (∑ g : G, (if g ∈ H then (1 : ℂ) else 0)) * ((p308_h H : ℂ) * (m : ℂ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ)) := by rw [h_i]
  have h_ip : ∑ g : G, (if g ∈ H then (1 : ℂ) else 0) * (r g⁻¹ * p308_B r H).trace =
      (p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ)) := by
    calc ∑ g : G, (if g ∈ H then (1 : ℂ) else 0) * (r g⁻¹ * p308_B r H).trace
        = ∑ g : G, (if g ∈ H then (1 : ℂ) else 0) * ((p308_h H : ℂ) * (m : ℂ)) :=
          Finset.sum_congr rfl (fun g _ => by
            by_cases hg : g ∈ H
            · rw [if_pos hg, p308_B_left r H g⁻¹ (H.inv_mem hg), htr]
            · rw [if_neg hg, zero_mul, zero_mul])
      _ = (∑ g : G, (if g ∈ H then (1 : ℂ) else 0)) * ((p308_h H : ℂ) * (m : ℂ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ)) := by rw [h_i]
  have h_p : ∑ g : G, (r g * p308_B r H).trace = 0 := by
    calc ∑ g : G, (r g * p308_B r H).trace = ((∑ g : G, r g) * p308_B r H).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
      _ = 0 := by rw [hsum0, Matrix.zero_mul, Matrix.trace_zero]
  have h_p' : ∑ g : G, (r g⁻¹ * p308_B r H).trace = 0 :=
    (Fintype.sum_equiv (Equiv.inv G) (fun g => (r g⁻¹ * p308_B r H).trace)
      (fun g => (r g * p308_B r H).trace) (fun _ => rfl)).trans h_p
  have h_pp : ∑ g : G, (r g * p308_B r H).trace * (r g⁻¹ * p308_B r H).trace =
      ((Fintype.card G : ℂ) / (d : ℂ)) * ((p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ))) := by
    calc ∑ g : G, (r g * p308_B r H).trace * (r g⁻¹ * p308_B r H).trace
        = ∑ g : G, (((r g * p308_B r H).trace • r g⁻¹) * p308_B r H).trace :=
          Finset.sum_congr rfl (fun g _ => by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
      _ = ((∑ g : G, (r g * p308_B r H).trace • r g⁻¹) * p308_B r H).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
      _ = ((((Fintype.card G : ℂ) / (d : ℂ)) • p308_B r H) * p308_B r H).trace := by rw [hinv]
      _ = ((Fintype.card G : ℂ) / (d : ℂ)) * ((p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ))) := by
          rw [Matrix.smul_mul, hBB, Matrix.trace_smul, Matrix.trace_smul, htr, smul_eq_mul,
            smul_eq_mul]
  have hconj : ∀ g : G, (starRingEnd ℂ) ((r g * p308_B r H).trace) =
      (r g⁻¹ * p308_B r H).trace := fun g => by
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hBh,
      p308_conjT r hU g, Matrix.trace_mul_comm]
  have hstar : ∀ g : G, (starRingEnd ℂ) ((Fintype.card G : ℂ) * (if g ∈ H then (1 : ℂ) else 0) -
      (p308_h H : ℂ) - (d : ℂ) * (r g * p308_B r H).trace) =
      (Fintype.card G : ℂ) * (if g ∈ H then (1 : ℂ) else 0) - (p308_h H : ℂ) -
        (d : ℂ) * (r g⁻¹ * p308_B r H).trace := fun g => by
    simp only [map_sub, map_mul, map_natCast, hconj g, p308_conj_ite]
  obtain ⟨R0, hR0, hR⟩ := p308_bessel_abs (fun g => if g ∈ H then (1 : ℂ) else 0)
    (fun g => (r g * p308_B r H).trace) (fun g => (r g⁻¹ * p308_B r H).trace)
    (Fintype.card G : ℂ) (p308_h H : ℂ) (d : ℂ) (p308_h H : ℂ)
    ((p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ)))
    (((Fintype.card G : ℂ) / (d : ℂ)) * ((p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ))))
    hstar h_ii h_i h_ip h_pi h_p h_p' h_pp
  have hdn : (d : ℂ) ^ 2 * ((Fintype.card G : ℂ) / (d : ℂ)) = (d : ℂ) * (Fintype.card G : ℂ) := by
    calc (d : ℂ) ^ 2 * ((Fintype.card G : ℂ) / (d : ℂ))
        = (d : ℂ) * (Fintype.card G : ℂ) * ((d : ℂ) * (d : ℂ)⁻¹) := by ring
      _ = (d : ℂ) * (Fintype.card G : ℂ) := by rw [mul_inv_cancel₀ hd0, mul_one]
  have hR2 : (R0 : ℂ) = (Fintype.card G : ℂ) * (p308_h H : ℂ) *
      ((Fintype.card G : ℂ) - (p308_h H : ℂ) - (d : ℂ) * ((p308_h H : ℂ) * (m : ℂ))) := by
    rw [hR]
    linear_combination ((p308_h H : ℂ) * ((p308_h H : ℂ) * (m : ℂ))) * hdn
  have hR3 : R0 = (Fintype.card G : ℝ) * (p308_h H : ℝ) *
      ((Fintype.card G : ℝ) - (p308_h H : ℝ) - (d : ℝ) * ((p308_h H : ℝ) * (m : ℝ))) := by
    exact_mod_cast hR2
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh_pos : (0 : ℝ) < (p308_h H : ℝ) := by exact_mod_cast p308_h_pos H
  have hfin : (0 : ℝ) ≤ (Fintype.card G : ℝ) - (p308_h H : ℝ) -
      (d : ℝ) * ((p308_h H : ℝ) * (m : ℝ)) := by
    by_contra hcon
    rw [not_le] at hcon
    have h9 := mul_neg_of_pos_of_neg (mul_pos hn_pos hh_pos) hcon
    linarith
  have hnat : ((p308_h H + d * (p308_h H * m) : ℕ) : ℝ) ≤ (Fintype.card G : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hnat

-- ===== Module T: action of the repaired operator =====

theorem p308_total_mulVec {G : Type} [Group G] {d : ℕ} (S : Finset G)
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (total S r).mulVec (fun p : Fin d × Fin d => X p.1 p.2) =
      fun p : Fin d × Fin d =>
        ((∑ g ∈ S, r g) * X + X * (∑ g ∈ S, r g⁻¹) + ∑ g ∈ S, r g * X * r g⁻¹) p.1 p.2 := by
  have ht : total S r = Matrix.kronecker (∑ g ∈ S, r g) (1 : Matrix (Fin d) (Fin d) ℂ) +
      Matrix.kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (∑ g ∈ S, (r g⁻¹).transpose) +
      ∑ g ∈ S, Matrix.kronecker (r g) (r g⁻¹).transpose := rfl
  rw [ht, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec]
  funext p
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.add_apply, Matrix.sum_apply,
    p308_kron_mulVec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.transpose_sum, Matrix.transpose_transpose]

theorem p308_T_apply {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) ℂ) (H : Subgroup G) [DecidablePred (fun g => g ∈ H)]
    (hd : 1 < d) (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ))
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : ∀ x, x ∈ H → r x * X * r x⁻¹ = X) :
    (total (Finset.univ.filter (fun g => g ∉ H)) r).mulVec
        (fun p : Fin d × Fin d => X p.1 p.2) =
      fun p : Fin d × Fin d =>
        ((- p308_B r H) * X + X * (- p308_B r H) +
          ((((Fintype.card G : ℂ) / (d : ℂ)) * X.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            (p308_h H : ℂ) • X)) p.1 p.2 := by
  have hsum0 := p308_sum_zero r hd hU hχ
  have hA := p308_A_eq r H hsum0
  have hA' := p308_A_inv_eq r H hU hsum0
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => g ∈ H)
    (fun g => r g * X * r g⁻¹)
  rw [p308_avg r hd hU hχ X] at h1
  have h2 : ∑ x ∈ Finset.univ.filter (fun g => g ∈ H), r x * X * r x⁻¹ =
      (p308_h H : ℂ) • X := by
    calc ∑ x ∈ Finset.univ.filter (fun g => g ∈ H), r x * X * r x⁻¹
        = ∑ _x ∈ Finset.univ.filter (fun g => g ∈ H), X :=
          Finset.sum_congr rfl (fun x hx => hX x (Finset.mem_filter.1 hx).2)
      _ = (p308_h H : ℂ) • X := by
          rw [Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ]
          rfl
  rw [h2] at h1
  have h3 : ∑ g ∈ Finset.univ.filter (fun g => g ∉ H), r g * X * r g⁻¹ =
      (((Fintype.card G : ℂ) / (d : ℂ)) * X.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (p308_h H : ℂ) • X := eq_sub_iff_add_eq'.2 h1
  rw [p308_total_mulVec, hA, hA', h3]

-- ===== Module F: assembly =====

theorem p308_core {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (fun g => g ∈ H)] (d : ℕ) (r : G →* Matrix (Fin d) (Fin d) ℂ)
    (hd : 1 < d) (hU : ∀ g i j, r g⁻¹ j i = star (r g i j))
    (hχ : characterNorm r = (Fintype.card G : ℂ))
    (hA : ∀ z : ℂ, (∑ g ∈ Finset.univ.filter (fun g => g ∉ H), r g) ≠
      z • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ∃ (eigenvalue : ℂ) (v : Fin d × Fin d → ℂ), v ≠ 0 ∧
      (total (Finset.univ.filter (fun g => g ∉ H)) r).mulVec v = eigenvalue • v ∧
      ∀ q : ℚ, eigenvalue ≠ (q : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsum0 := p308_sum_zero r hd hU hχ
  have hAeq := p308_A_eq r H hsum0
  have hBne : ∀ z : ℂ, p308_B r H ≠ z • (1 : Matrix (Fin d) (Fin d) ℂ) := fun z hz =>
    hA (-z) (by rw [hAeq, hz, neg_smul])
  obtain ⟨m, htr, hm1, hmd⟩ := p308_m_exists r H hU hBne
  have hbes := p308_bessel r H hd hU hχ m htr
  have hhpos := p308_h_pos H
  have hlag := p308_lagrange H
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = H.index := ⟨_, rfl⟩
  rw [← hj] at hlag
  have hdj : d + 1 ≤ j := by
    have h1 : p308_h H * (1 + d * m) ≤ p308_h H * j := by
      rw [hlag]
      calc p308_h H * (1 + d * m) = p308_h H + d * (p308_h H * m) := by ring
        _ ≤ Fintype.card G := hbes
    have h2 : 1 + d * m ≤ j := Nat.le_of_mul_le_mul_left h1 hhpos
    have h3 : d * 1 ≤ d * m := Nat.mul_le_mul_left d hm1
    linarith
  have hnC : (Fintype.card G : ℂ) = (p308_h H : ℂ) * (j : ℂ) := by
    rw [← hlag, Nat.cast_mul]
  have hc : ((Fintype.card G : ℂ) / (d : ℂ)) * (d : ℂ) = (Fintype.card G : ℂ) := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (((Fintype.card G : ℂ) + 2 * (p308_h H : ℂ)) ^ 2 -
      8 * (((Fintype.card G : ℂ) / (d : ℂ)) * ((p308_h H : ℂ) * (m : ℂ)))) (n := 2)
    (by norm_num)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ,
      lam = (((Fintype.card G : ℂ) - 4 * (p308_h H : ℂ)) + w) / 2 := ⟨_, rfl⟩
  have hquad : lam ^ 2 + (4 * (p308_h H : ℂ) - (Fintype.card G : ℂ)) * lam +
      3 * (p308_h H : ℂ) ^ 2 - 3 * (p308_h H : ℂ) * (Fintype.card G : ℂ) +
      2 * ((Fintype.card G : ℂ) / (d : ℂ)) * ((p308_h H : ℂ) * (m : ℂ)) = 0 := by
    rw [hlam]
    linear_combination (1 / 4 : ℂ) * hw
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin d) (Fin d) ℂ,
      X = (lam + 3 * (p308_h H : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (-2 : ℂ) • p308_B r H := ⟨_, rfl⟩
  refine ⟨lam, fun p => X p.1 p.2, ?_, ?_, ?_⟩
  · -- the vector is not zero, because B is not scalar
    intro hv
    apply hBne ((lam + 3 * (p308_h H : ℂ)) / 2)
    ext i k
    have h1 := congr_fun hv (i, k)
    rw [hX] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination (-1 / 2 : ℂ) * h1
  · -- the eigenvector equation
    have hXinv : ∀ x, x ∈ H → r x * X * r x⁻¹ = X := by
      intro x hx
      have h1 : r x * (1 : Matrix (Fin d) (Fin d) ℂ) * r x⁻¹ = 1 := by
        rw [Matrix.mul_one, ← map_mul r x x⁻¹, mul_inv_cancel, map_one]
      have h2 : r x * p308_B r H * r x⁻¹ = p308_B r H := by
        rw [p308_B_left r H x hx, p308_B_right r H x⁻¹ (H.inv_mem hx)]
      rw [hX]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
    have hT := p308_T_apply r H hd hU hχ X hXinv
    have heig := p308_eigen_matrix (p308_B r H) X (Fintype.card G : ℂ) (p308_h H : ℂ)
      ((Fintype.card G : ℂ) / (d : ℂ)) ((p308_h H : ℂ) * (m : ℂ)) lam hX (p308_B_sq r H) htr hc
      hquad
    refine hT.trans ?_
    funext p
    exact congr_fun (congr_fun heig p.1) p.2
  · -- the eigenvalue is not rational
    intro q hq
    have hwq : w = 2 * (q : ℂ) - (Fintype.card G : ℂ) + 4 * (p308_h H : ℂ) := by
      linear_combination (2 : ℂ) * hq - 2 * hlam
    have hhQ : (p308_h H : ℚ) ≠ 0 := by exact_mod_cast hhpos.ne'
    have key : (w * (d : ℂ)) ^ 2 = (p308_h H : ℂ) ^ 2 *
        ((d : ℂ) * (((j : ℂ) + 2) ^ 2 * (d : ℂ) - 8 * (j : ℂ) * (m : ℂ))) := by
      linear_combination (d : ℂ) ^ 2 * hw -
        (8 * (p308_h H : ℂ) * (m : ℂ) * (d : ℂ)) * hc +
        ((d : ℂ) ^ 2 * ((Fintype.card G : ℂ) + (p308_h H : ℂ) * (j : ℂ) + 4 * (p308_h H : ℂ)) -
          8 * (p308_h H : ℂ) * (m : ℂ) * (d : ℂ)) * hnC
    have hρ : (((2 * q - (p308_h H : ℚ) * (j : ℚ) + 4 * (p308_h H : ℚ)) * (d : ℚ) : ℚ) : ℂ) =
        w * (d : ℂ) := by
      push_cast
      linear_combination (-(d : ℂ)) * hwq + (d : ℂ) * hnC
    have hQ : ((2 * q - (p308_h H : ℚ) * (j : ℚ) + 4 * (p308_h H : ℚ)) * (d : ℚ)) ^ 2 =
        (p308_h H : ℚ) ^ 2 *
          (((d : ℤ) * (((j : ℤ) + 2) ^ 2 * (d : ℤ) - 8 * (j : ℤ) * (m : ℤ)) : ℤ) : ℚ) := by
      have hC : ((((2 * q - (p308_h H : ℚ) * (j : ℚ) + 4 * (p308_h H : ℚ)) * (d : ℚ)) ^ 2 : ℚ) : ℂ) =
          (((p308_h H : ℚ) ^ 2 *
            (((d : ℤ) * (((j : ℤ) + 2) ^ 2 * (d : ℤ) - 8 * (j : ℤ) * (m : ℤ)) : ℤ) : ℚ) : ℚ) : ℂ) := by
        rw [Rat.cast_pow, hρ, key]
        push_cast
        ring
      exact Rat.cast_injective hC
    have hsqQ : IsSquare
        ((((d : ℤ) * (((j : ℤ) + 2) ^ 2 * (d : ℤ) - 8 * (j : ℤ) * (m : ℤ)) : ℤ) : ℚ)) := by
      refine ⟨(2 * q - (p308_h H : ℚ) * (j : ℚ) + 4 * (p308_h H : ℚ)) * (d : ℚ) / (p308_h H : ℚ), ?_⟩
      rw [div_mul_div_comm, ← pow_two, ← pow_two, hQ]
      exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hhQ)).symm
    obtain ⟨a, ha⟩ := Rat.isSquare_intCast_iff.1 hsqQ
    exact p308_dio (d : ℤ) (m : ℤ) (j : ℤ) a (by exact_mod_cast hm1) (by exact_mod_cast hmd)
      (by exact_mod_cast hdj) ha.symm

end Mo503465Corrected

open OMA.S_mo_503465 Mo503465Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_503465.main := by
  intro G _ _ H _ d r _ _ hd hU hχ
  exact p308_core H d r hd hU hχ
