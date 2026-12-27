import OMAStatements.S_oeis_a355401

import Mathlib

/-!
# A355401: all three conjectures, for every integer q

Only ring identities in ℤ are used. From the recursion of M: a second Pascal rule M(n+1,k+1) = M(n,k+1) +
q^(n−k) M(n,k), and the trinomial revision M(a+j+c+1,a+j+1) M(a+j+1,a+1) = M(a+j+c+1,a+1) M(j+c+1,j+1). With
h(e) = q^((e−1)e): Σ_{e≤i} M(i,e) h(e) M(s+1,s+1−e) = M(s+i,s); since the truncations of M are unitriangular,
this gives T(n,k) = h(n−k) M(n,k) (conjectures 1 and 2). The recursion of g then says Σ_j M(D+2,j+1) g(j)
h(D+1−j) = 0, and with the trinomial revision the product of the truncation of T with R is the identity.
-/

namespace OeisA355401Corrected
open OMA.S_oeis_a355401

-- MODULE 1: basic facts on M and the second Pascal rule
theorem p480_M_succ (q : ℤ) (n k : ℕ) : M q (n + 1) (k + 1) = M q n k + q ^ k * M q n (k + 1) := by
  rw [M]

theorem p480_M_zero_col (q : ℤ) (n : ℕ) : M q (n + 1) 0 = 0 := by
  rw [M]

theorem p480_M_above (q : ℤ) : ∀ n k : ℕ, n < k → M q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [M]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [p480_M_succ, ih k (by omega), ih (k + 1) (by omega)]
      ring

theorem p480_M_diag (q : ℤ) : ∀ n : ℕ, M q n n = 1 := by
  intro n
  induction n with
  | zero => rw [M]
  | succ n ih =>
    rw [p480_M_succ, ih, p480_M_above q n (n + 1) (by omega)]
    ring

theorem p480_M_col1 (q : ℤ) : ∀ n : ℕ, M q (n + 1) 1 = 1 := by
  intro n
  induction n with
  | zero => exact p480_M_diag q 1
  | succ n ih =>
    have h := p480_M_succ q (n + 1) 0
    rw [p480_M_zero_col, ih] at h
    exact h.trans (by ring)

theorem p480_P2 (q : ℤ) : ∀ n k : ℕ, k ≤ n →
    M q (n + 1) (k + 1) = M q n (k + 1) + q ^ (n - k) * M q n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [p480_M_diag q (0 + 1), p480_M_above q 0 (0 + 1) (by omega), p480_M_diag q 0, Nat.sub_self]
    ring
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · have h1 := p480_M_col1 q (n + 1)
      have h2 := p480_M_col1 q n
      have h3 := p480_M_zero_col q n
      show M q (n + 1 + 1) 1 = M q (n + 1) 1 + q ^ (n + 1 - 0) * M q (n + 1) 0
      rw [h1, h2, h3]
      ring
    · by_cases hkn : k = n
      · subst hkn
        rw [p480_M_diag q (k + 1 + 1), p480_M_above q (k + 1) (k + 1 + 1) (by omega), p480_M_diag q (k + 1),
          Nat.sub_self]
        ring
      · obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - k - 1, by omega⟩
        have a1 := p480_M_succ q (k + 1 + j + 1) (k + 1)
        have a2 := p480_M_succ q (k + 1 + j) (k + 1)
        have a3 := p480_M_succ q (k + 1 + j) k
        have i1 := ih k (by omega)
        have i2 := ih (k + 1) (by omega)
        rw [show k + 1 + j - k = j + 1 by omega] at i1
        rw [show k + 1 + j - (k + 1) = j by omega] at i2
        rw [show k + 1 + j + 1 - (k + 1) = j + 1 by omega]
        linear_combination a1 + i1 + q ^ (k + 1) * i2 - a2 - q ^ (j + 1) * a3

-- MODULE 2: trinomial revision for the Gaussian binomials M q (N + 1) (K + 1)
theorem p480_tri_step (q : ℤ) (a j c : ℕ)
    (h1 : M q (a + j + c + 3) (a + j + 2) * M q (a + j + 2) (a + 1) =
      M q (a + j + c + 3) (a + 1) * M q (j + c + 3) (j + 2))
    (h2 : M q (a + j + c + 3) (a + j + 2) * M q (a + j + 2) (a + 2) =
      M q (a + j + c + 3) (a + 2) * M q (j + c + 2) (j + 1))
    (h3 : M q (a + j + c + 3) (a + j + 3) * M q (a + j + 3) (a + 2) =
      M q (a + j + c + 3) (a + 2) * M q (j + c + 2) (j + 2)) :
    M q (a + j + c + 4) (a + j + 3) * M q (a + j + 3) (a + 2) =
      M q (a + j + c + 4) (a + 2) * M q (j + c + 3) (j + 2) := by
  have a1 : M q (a + j + c + 4) (a + j + 3) =
      M q (a + j + c + 3) (a + j + 2) + q ^ (a + j + 2) * M q (a + j + c + 3) (a + j + 3) :=
    p480_M_succ q _ _
  have a2 : M q (a + j + 3) (a + 2) = M q (a + j + 2) (a + 1) + q ^ (a + 1) * M q (a + j + 2) (a + 2) :=
    p480_M_succ q _ _
  have a3 : M q (a + j + c + 4) (a + 2) =
      M q (a + j + c + 3) (a + 1) + q ^ (a + 1) * M q (a + j + c + 3) (a + 2) :=
    p480_M_succ q _ _
  have a4 : M q (j + c + 3) (j + 2) = M q (j + c + 2) (j + 1) + q ^ (j + 1) * M q (j + c + 2) (j + 2) :=
    p480_M_succ q _ _
  linear_combination M q (a + j + 3) (a + 2) * a1 + M q (a + j + c + 3) (a + j + 2) * a2 + h1
    + q ^ (a + 1) * h2 + q ^ (a + j + 2) * h3 - M q (j + c + 3) (j + 2) * a3
    - q ^ (a + 1) * M q (a + j + c + 3) (a + 2) * a4

theorem p480_tri (q : ℤ) : ∀ a j c : ℕ,
    M q (a + j + c + 1) (a + j + 1) * M q (a + j + 1) (a + 1) =
      M q (a + j + c + 1) (a + 1) * M q (j + c + 1) (j + 1) := by
  intro a
  induction a with
  | zero =>
    intro j c
    simp only [Nat.zero_add]
    rw [p480_M_col1 q j, p480_M_col1 q (j + c)]
    ring
  | succ a iha =>
    intro j
    induction j with
    | zero =>
      intro c
      simp only [Nat.add_zero, Nat.zero_add]
      rw [p480_M_diag q (a + 1 + 1), p480_M_col1 q c]
    | succ j ihj =>
      intro c
      induction c with
      | zero =>
        simp only [Nat.add_zero]
        rw [p480_M_diag q (a + 1 + (j + 1) + 1), p480_M_diag q (j + 1 + 1)]
        ring
      | succ c ihc =>
        have h1 := iha (j + 1) (c + 1)
        have h2 := ihj (c + 1)
        have s := p480_tri_step q a j c (by convert h1 using 3 <;> omega) (by convert h2 using 3 <;> omega)
          (by convert ihc using 3 <;> omega)
        convert s using 3 <;> omega

-- MODULE 3: the weights h, v and the identity K
def p480_h (q : ℤ) (d : ℕ) : ℤ := q ^ ((d - 1) * d)

def p480_v (q : ℤ) (s e : ℕ) : ℤ := p480_h q e * M q (s + 1) (s + 1 - e)

theorem p480_h_zero (q : ℤ) : p480_h q 0 = 1 := by
  unfold p480_h
  rw [Nat.mul_zero, pow_zero]

theorem p480_h_succ (q : ℤ) (e : ℕ) : p480_h q (e + 1) = p480_h q e * q ^ (2 * e) := by
  unfold p480_h
  rw [← pow_add]
  congr 1
  cases e with
  | zero => rfl
  | succ e =>
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring

theorem p480_v_zero (q : ℤ) (s : ℕ) : p480_v q s 0 = 1 := by
  unfold p480_v
  rw [p480_h_zero, Nat.sub_zero, p480_M_diag q (s + 1)]
  ring

theorem p480_v_base (q : ℤ) (e : ℕ) : p480_v q 0 (e + 1) = 0 := by
  unfold p480_v
  rw [show 0 + 1 - (e + 1) = 0 by omega, p480_M_zero_col q 0]
  ring

theorem p480_V1 (q : ℤ) (s e : ℕ) :
    p480_v q (s + 1) (e + 1) = p480_v q s (e + 1) + q ^ s * q ^ e * p480_v q s e := by
  unfold p480_v
  by_cases hes : e ≤ s
  · obtain ⟨r, rfl⟩ : ∃ r, s = e + r := ⟨s - e, by omega⟩
    rw [show e + r + 1 + 1 - (e + 1) = r + 1 by omega, show e + r + 1 - (e + 1) = r by omega,
      show e + r + 1 - e = r + 1 by omega, p480_M_succ q (e + r + 1) r, p480_h_succ]
    ring
  · rw [show s + 1 + 1 - (e + 1) = 0 by omega, show s + 1 - (e + 1) = 0 by omega,
      show s + 1 - e = 0 by omega, p480_M_zero_col q (s + 1), p480_M_zero_col q s]
    ring

theorem p480_V2 (q : ℤ) (s e : ℕ) :
    p480_v q (s + 1) (e + 1) = q ^ (2 * e) * p480_v q s e + q ^ (e + 1) * p480_v q s (e + 1) := by
  unfold p480_v
  rw [p480_h_succ]
  by_cases hes : e < s
  · obtain ⟨r, rfl⟩ : ∃ r, s = e + r + 1 := ⟨s - e - 1, by omega⟩
    have hp := p480_P2 q (e + r + 1 + 1) (r + 1) (by omega)
    rw [show e + r + 1 + 1 - (r + 1) = e + 1 by omega] at hp
    rw [show e + r + 1 + 1 + 1 - (e + 1) = r + 1 + 1 by omega, show e + r + 1 + 1 - (e + 1) = r + 1 by omega,
      show e + r + 1 + 1 - e = r + 1 + 1 by omega, hp]
    ring
  · by_cases hes2 : e = s
    · subst hes2
      rw [show e + 1 + 1 - (e + 1) = 1 by omega, show e + 1 - (e + 1) = 0 by omega,
        show e + 1 - e = 1 by omega, p480_M_col1 q (e + 1), p480_M_col1 q e, p480_M_zero_col q e]
      ring
    · rw [show s + 1 + 1 - (e + 1) = 0 by omega, show s + 1 - (e + 1) = 0 by omega,
        show s + 1 - e = 0 by omega, p480_M_zero_col q (s + 1), p480_M_zero_col q s]
      ring

theorem p480_K (q : ℤ) : ∀ s i : ℕ,
    ∑ e ∈ Finset.range (i + 1), M q i e * p480_v q s e = M q (s + i) s := by
  intro s
  induction s with
  | zero =>
    intro i
    rw [Finset.sum_range_succ', p480_v_zero, Nat.zero_add,
      Finset.sum_eq_zero (fun e _ => by rw [p480_v_base]; ring)]
    ring
  | succ s ihs =>
    intro i
    induction i with
    | zero =>
      rw [Finset.sum_range_one, p480_v_zero, p480_M_diag q 0, Nat.add_zero, p480_M_diag q (s + 1)]
      ring
    | succ i ihi =>
      have hL : M q (s + 1 + (i + 1)) (s + 1) = M q (s + (i + 1)) s + q ^ s * M q (s + 1 + i) (s + 1) := by
        rw [show s + 1 + (i + 1) = s + i + 1 + 1 by omega, show s + (i + 1) = s + i + 1 by omega,
          show s + 1 + i = s + i + 1 by omega]
        exact p480_M_succ q (s + i + 1) s
      rw [hL, ← ihs (i + 1), ← ihi]
      have hA : ∑ e ∈ Finset.range (i + 1), M q i e * q ^ e * p480_v q s e =
          ∑ e ∈ Finset.range i, M q i (e + 1) * q ^ (e + 1) * p480_v q s (e + 1) + M q i 0 := by
        rw [Finset.sum_range_succ', p480_v_zero, pow_zero, mul_one, mul_one]
      have hB : ∑ e ∈ Finset.range (i + 1), M q i (e + 1) * q ^ (2 * e) * p480_v q s e =
          ∑ e ∈ Finset.range i, M q i (e + 1) * q ^ (2 * e) * p480_v q s e := by
        rw [Finset.sum_range_succ, p480_M_above q i (i + 1) (by omega)]
        ring
      have hR : ∑ e ∈ Finset.range (i + 1), M q i e * p480_v q (s + 1) e =
          ∑ e ∈ Finset.range i, M q i (e + 1) * q ^ (2 * e) * p480_v q s e +
          ∑ e ∈ Finset.range i, M q i (e + 1) * q ^ (e + 1) * p480_v q s (e + 1) + M q i 0 := by
        rw [Finset.sum_range_succ', p480_v_zero, mul_one, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [p480_V2]
        ring
      have hT : ∀ e : ℕ, M q (i + 1) (e + 1) * p480_v q (s + 1) (e + 1) -
          M q (i + 1) (e + 1) * p480_v q s (e + 1) =
          q ^ s * (M q i e * q ^ e * p480_v q s e + M q i (e + 1) * q ^ (2 * e) * p480_v q s e) := by
        intro e
        rw [p480_V1, p480_M_succ]
        ring
      have hD : ∑ e ∈ Finset.range (i + 1 + 1), M q (i + 1) e * p480_v q (s + 1) e -
          ∑ e ∈ Finset.range (i + 1 + 1), M q (i + 1) e * p480_v q s e =
          q ^ s * (∑ e ∈ Finset.range (i + 1), M q i e * q ^ e * p480_v q s e +
            ∑ e ∈ Finset.range (i + 1), M q i (e + 1) * q ^ (2 * e) * p480_v q s e) := by
        rw [Finset.sum_range_succ' _ (i + 1), Finset.sum_range_succ' _ (i + 1), p480_v_zero, p480_v_zero,
          add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun e _ => hT e),
          ← Finset.mul_sum, Finset.sum_add_distrib]
      linear_combination hD + q ^ s * hA + q ^ s * hB - q ^ s * hR

-- MODULE 4: the closed form of T (conjectures 1 and 2)
theorem p480_Mtrunc_det (q : ℤ) (N : ℕ) : (Mtrunc q N).det = 1 := by
  have hl : (Mtrunc q N).IsLowerTriangular := by
    intro i j hij
    exact p480_M_above q i.val j.val (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij))
  rw [Matrix.det_of_isLowerTriangular _ hl]
  exact Finset.prod_eq_one (fun i _ => p480_M_diag q i.val)

theorem p480_T_aux (q : ℤ) (s d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), I q d i * M q (s + i) s = p480_v q s d := by
  have hinv : (Mtrunc q (d + 1))⁻¹ * Mtrunc q (d + 1) = 1 :=
    Matrix.nonsing_inv_mul _ (by rw [p480_Mtrunc_det]; exact isUnit_one)
  have hAt : ∀ i : Fin (d + 1),
      Matrix.mulVec (Mtrunc q (d + 1)) (fun e : Fin (d + 1) => p480_v q s e.val) i = M q (s + i.val) s := by
    intro i
    rw [← p480_K q s i.val]
    show ∑ e : Fin (d + 1), M q i.val e.val * p480_v q s e.val = _
    rw [Fin.sum_univ_eq_sum_range (fun e => M q i.val e * p480_v q s e) (d + 1)]
    symm
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      have := i.isLt
      omega
    · intro x _ hx
      rw [Finset.mem_range] at hx
      rw [p480_M_above q i.val x (by omega)]
      ring
  have hI : ∀ i : Fin (d + 1), I q d i.val = (Mtrunc q (d + 1))⁻¹ (Fin.last d) i := by
    intro i
    unfold I
    exact dif_pos (Nat.le_of_lt_succ i.isLt)
  have h1 : ∑ i ∈ Finset.range (d + 1), I q d i * M q (s + i) s =
      ∑ i : Fin (d + 1), (Mtrunc q (d + 1))⁻¹ (Fin.last d) i * M q (s + i.val) s := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => I q d i * M q (s + i) s) (d + 1)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show I q d i.val * M q (s + i.val) s = _
    rw [hI i]
  have h2 : ∑ i : Fin (d + 1), (Mtrunc q (d + 1))⁻¹ (Fin.last d) i * M q (s + i.val) s =
      Matrix.mulVec ((Mtrunc q (d + 1))⁻¹ * Mtrunc q (d + 1)) (fun e : Fin (d + 1) => p480_v q s e.val)
        (Fin.last d) := by
    rw [← Matrix.mulVec_mulVec]
    show _ = ∑ i : Fin (d + 1), (Mtrunc q (d + 1))⁻¹ (Fin.last d) i *
      Matrix.mulVec (Mtrunc q (d + 1)) (fun e : Fin (d + 1) => p480_v q s e.val) i
    exact Finset.sum_congr rfl (fun i _ => by rw [hAt i])
  rw [h1, h2, hinv, Matrix.one_mulVec, Fin.val_last]

theorem p480_T_closed (q : ℤ) (n k : ℕ) (hk : k ≤ n) : T q n k = p480_h q (n - k) * M q n k := by
  unfold T
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_pos rfl]
    cases n with
    | zero => rw [Nat.sub_self, p480_h_zero, p480_M_diag q 0, pow_zero, mul_one]
    | succ n => rw [p480_M_zero_col, mul_zero, pow_succ, mul_zero]
  · rw [if_neg hk0]
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, p480_T_aux q s (s + 1 - k)]
    unfold p480_v
    rw [show s + 1 - (s + 1 - k) = k by omega]

theorem p480_c2 (q : ℤ) (n k : ℕ) (hk : k ≤ n) : T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k :=
  p480_T_closed q n k hk

theorem p480_c1 (q : ℤ) (n : ℕ) : T q (n + 1) 1 = q ^ (n * n - n) := by
  rw [p480_T_closed q (n + 1) 1 (by omega), p480_M_col1, mul_one]
  unfold p480_h
  congr 1
  rw [Nat.add_sub_cancel]
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.add_sub_cancel]

-- MODULE 5: the convolution inverse g and the inverse matrix (conjecture 3)
theorem p480_g_succ (q : ℤ) (n : ℕ) : g q (n + 1) =
    -∑ i : Fin (n + 1), M q (n + 2) (i.val + 1) * g q i.val * T q (n + 2 - i.val) 1 := by
  rw [g]

theorem p480_g_zero (q : ℤ) : g q 0 = 1 := by
  rw [g]

theorem p480_conv (q : ℤ) (D : ℕ) :
    ∑ j ∈ Finset.range (D + 1 + 1), M q (D + 2) (j + 1) * g q j * p480_h q (D + 1 - j) = 0 := by
  have hg := p480_g_succ q D
  rw [Fin.sum_univ_eq_sum_range (fun i => M q (D + 2) (i + 1) * g q i * T q (D + 2 - i) 1) (D + 1)] at hg
  have hs : ∑ i ∈ Finset.range (D + 1), M q (D + 2) (i + 1) * g q i * T q (D + 2 - i) 1 =
      ∑ i ∈ Finset.range (D + 1), M q (D + 2) (i + 1) * g q i * p480_h q (D + 1 - i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [show D + 2 - i = D + 1 - i + 1 by omega, p480_T_closed q (D + 1 - i + 1) 1 (by omega),
      p480_M_col1, Nat.add_sub_cancel, mul_one]
  have hd : M q (D + 2) (D + 1 + 1) = 1 := p480_M_diag q (D + 2)
  rw [Finset.sum_range_succ, hg, hs, hd, Nat.sub_self, p480_h_zero]
  ring

theorem p480_entry (q : ℤ) (N n k : ℕ) (hn : n < N) (hk : k < N) :
    ∑ m ∈ Finset.range N, (if m ≤ n then T q n m else 0) * R q m k = if n = k then 1 else 0 := by
  by_cases hnk : n < k
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    by_cases hm : m ≤ n
    · unfold R
      rw [if_neg (show ¬ k ≤ m by omega), mul_zero]
    · rw [if_neg hm, zero_mul]
  · rcases k with _ | a
    · rw [Finset.sum_eq_single 0]
      · unfold R T
        rw [if_pos (Nat.zero_le n), if_pos rfl, if_pos (Nat.le_refl 0), p480_g_zero, p480_M_diag q 0]
        cases n with
        | zero => rw [if_pos rfl, pow_zero]; ring
        | succ n => rw [if_neg (by omega), pow_succ]; ring
      · intro m _ hm0
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        unfold R
        rw [if_pos (Nat.zero_le _), p480_M_zero_col]
        ring
      · intro h0
        exact absurd (Finset.mem_range.mpr hk) h0
    · obtain ⟨D, rfl⟩ : ∃ D, n = a + 1 + D := ⟨n - (a + 1), by omega⟩
      have hsub : ∑ m ∈ Finset.Ico (a + 1) (a + 1 + D + 1), (if m ≤ a + 1 + D then T q (a + 1 + D) m else 0) *
          R q m (a + 1) =
          ∑ m ∈ Finset.range N, (if m ≤ a + 1 + D then T q (a + 1 + D) m else 0) * R q m (a + 1) := by
        apply Finset.sum_subset
        · intro x hx
          rw [Finset.mem_Ico] at hx
          rw [Finset.mem_range]
          omega
        · intro x _ hx
          rw [Finset.mem_Ico] at hx
          by_cases hm : x ≤ a + 1 + D
          · unfold R
            rw [if_neg (show ¬ a + 1 ≤ x by omega), mul_zero]
          · rw [if_neg hm, zero_mul]
      have hterm : ∀ j ∈ Finset.range (D + 1),
          (if a + 1 + j ≤ a + 1 + D then T q (a + 1 + D) (a + 1 + j) else 0) * R q (a + 1 + j) (a + 1) =
          M q (a + 1 + D) (a + 1) * (M q (D + 1) (j + 1) * g q j * p480_h q (D - j)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have ht := p480_tri q a j (D - j)
        rw [show a + j + (D - j) + 1 = a + 1 + D by omega, show a + j + 1 = a + 1 + j by omega,
          show j + (D - j) + 1 = D + 1 by omega] at ht
        unfold R
        rw [if_pos (by omega), if_pos (by omega), p480_T_closed q (a + 1 + D) (a + 1 + j) (by omega),
          show a + 1 + D - (a + 1 + j) = D - j by omega, show a + 1 + j - (a + 1) = j by omega]
        linear_combination (p480_h q (D - j) * g q j) * ht
      rw [← hsub, Finset.sum_Ico_eq_sum_range, show a + 1 + D + 1 - (a + 1) = D + 1 by omega,
        Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      rcases D with _ | D
      · rw [Finset.sum_range_one, if_pos rfl, p480_g_zero, Nat.sub_self, p480_h_zero,
          p480_M_diag q (a + 1 + 0), p480_M_diag q (0 + 1)]
        ring
      · rw [p480_conv q D, if_neg (by omega), mul_zero]

theorem p480_inv (q : ℤ) (N : ℕ) : (Ttrunc q N)⁻¹ = Matrix.of fun i j : Fin N => R q i j := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply]
  have h := p480_entry q N i.val j.val i.isLt j.isLt
  have h' := (Fin.sum_univ_eq_sum_range
    (fun m => (if m ≤ i.val then T q i.val m else 0) * R q m j.val) N).trans h
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    rw [if_pos rfl] at h'
    exact h'
  · rw [Matrix.one_apply_ne hij]
    rw [if_neg (fun hv => hij (Fin.ext hv))] at h'
    exact h'

theorem p480_c4 (q : ℤ) (n : ℕ) : g q n = R q (n + 1) 1 := by
  unfold R
  rw [if_pos (by omega), Nat.add_sub_cancel, p480_M_col1, mul_one]

end OeisA355401Corrected

open OMA.S_oeis_a355401 OeisA355401Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a355401.main := by
  intro q
  exact ⟨⟨p480_c1 q, p480_c2 q⟩, p480_inv q, p480_c4 q⟩
