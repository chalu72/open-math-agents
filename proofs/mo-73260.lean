import OMAStatements.S_mo_73260

import Mathlib

/-!
# mo-73260: the 3 by 3 generalized Vandermonde determinant at real nodes of arbitrary sign

D = 0 iff some non-zero f(t) = A + B t^m + C t^n vanishes at the three nodes. Such f has at most two non-negative
zeros (Rolle twice), and two positive zeros force the sign pattern (+,-,+) or (-,+,-). The parity cases reduce to
these two facts by t ↦ |t| and t ↦ -t; the zero-node case is direct; the mixed-sign case is a strictly monotone
function of the third node and the intermediate value theorem.
-/

namespace Mo73260Corrected
open OMA.S_mo_73260

theorem p536_vm (m n : ℕ) (x v : Fin 3 → ℝ) (j : Fin 3) :
    Matrix.vecMul v (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)) j =
      v 0 + v 1 * x j ^ m + v 2 * x j ^ n := by
  have e : Matrix.vecMul v (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)) j =
      v 0 * x j ^ 0 + v 1 * x j ^ m + v 2 * x j ^ n :=
    Matrix.vec3_dotProduct v (fun i => (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)) i j)
  rw [e, pow_zero, mul_one]

theorem p536_dep (m n : ℕ) (x : Fin 3 → ℝ) :
    (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)).det = 0 ↔
      ∃ A B C : ℝ, ¬(A = 0 ∧ B = 0 ∧ C = 0) ∧ ∀ j, A + B * x j ^ m + C * x j ^ n = 0 := by
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_⟩
    · rintro ⟨h0, h1, h2⟩
      apply hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro j
      have hj := congrFun h j
      rw [p536_vm] at hj
      exact hj
  · rintro ⟨A, B, C, hne, hf⟩
    refine ⟨![A, B, C], ?_, ?_⟩
    · intro hv
      have h0 : A = 0 := congrFun hv 0
      have h1 : B = 0 := congrFun hv 1
      have h2 : C = 0 := congrFun hv 2
      exact hne ⟨h0, h1, h2⟩
    · funext j
      rw [p536_vm]
      exact hf j

theorem p536_det3 (m n : ℕ) (a b t : ℝ) :
    (Matrix.of fun i j : Fin 3 => ![a, b, t] j ^ (![0, m, n] i)).det =
      (a ^ m * b ^ n - b ^ m * a ^ n) + (-(b ^ n - a ^ n)) * t ^ m + (b ^ m - a ^ m) * t ^ n := by
  rw [Matrix.det_fin_three]
  have e : (a ^ 0 * b ^ m * t ^ n - a ^ 0 * t ^ m * b ^ n - b ^ 0 * a ^ m * t ^ n + b ^ 0 * t ^ m * a ^ n
      + t ^ 0 * a ^ m * b ^ n - t ^ 0 * b ^ m * a ^ n) =
      (a ^ m * b ^ n - b ^ m * a ^ n) + (-(b ^ n - a ^ n)) * t ^ m + (b ^ m - a ^ m) * t ^ n := by
    simp only [pow_zero]
    ring
  exact e

theorem p536_hd (p q : ℕ) (A B C t : ℝ) :
    HasDerivAt (fun t : ℝ => A + B * t ^ (p + 1) + C * t ^ (p + 1 + q))
      (t ^ p * (((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * t ^ q)) t := by
  have h0 : HasDerivAt (fun _ : ℝ => A) 0 t := hasDerivAt_const t A
  have h1 : HasDerivAt (fun t : ℝ => t ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * t ^ (p + 1 - 1)) t :=
    hasDerivAt_pow (p + 1) t
  have h2 : HasDerivAt (fun t : ℝ => t ^ (p + 1 + q)) (((p + 1 + q : ℕ) : ℝ) * t ^ (p + 1 + q - 1)) t :=
    hasDerivAt_pow (p + 1 + q) t
  have h3 := (h0.add (h1.const_mul B)).add (h2.const_mul C)
  have e1 : p + 1 - 1 = p := by omega
  have e2 : p + 1 + q - 1 = p + q := by omega
  refine h3.congr_deriv ?_
  rw [e1, e2]
  push_cast
  ring

theorem p536_P (m q : ℕ) (A B C a b c : ℝ) (hm : 0 < m) (hq : 0 < q) (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (fa : A + B * a ^ m + C * a ^ (m + q) = 0) (fb : A + B * b ^ m + C * b ^ (m + q) = 0)
    (fc : A + B * c ^ m + C * c ^ (m + q) = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hcont : Continuous (fun t : ℝ => A + B * t ^ (p + 1) + C * t ^ (p + 1 + q)) := by fun_prop
  obtain ⟨ξ1, ⟨h1a, h1b⟩, e1⟩ := exists_hasDerivAt_eq_zero
    (f := fun t : ℝ => A + B * t ^ (p + 1) + C * t ^ (p + 1 + q))
    (f' := fun t : ℝ => t ^ p * (((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * t ^ q))
    hab hcont.continuousOn (fa.trans fb.symm) (fun t _ => p536_hd p q A B C t)
  obtain ⟨ξ2, ⟨h2a, h2b⟩, e2⟩ := exists_hasDerivAt_eq_zero
    (f := fun t : ℝ => A + B * t ^ (p + 1) + C * t ^ (p + 1 + q))
    (f' := fun t : ℝ => t ^ p * (((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * t ^ q))
    hbc hcont.continuousOn (fb.trans fc.symm) (fun t _ => p536_hd p q A B C t)
  have e1' : ξ1 ^ p * (((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * ξ1 ^ q) = 0 := e1
  have e2' : ξ2 ^ p * (((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * ξ2 ^ q) = 0 := e2
  have h1pos : 0 < ξ1 := lt_of_le_of_lt ha h1a
  have h2pos : 0 < ξ2 := lt_trans h1pos (lt_trans h1b h2a)
  have g1 : ((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * ξ1 ^ q = 0 :=
    (mul_eq_zero.mp e1').resolve_left (pow_ne_zero p (ne_of_gt h1pos))
  have g2 : ((p : ℝ) + 1) * B + ((p : ℝ) + 1 + (q : ℝ)) * C * ξ2 ^ q = 0 :=
    (mul_eq_zero.mp e2').resolve_left (pow_ne_zero p (ne_of_gt h2pos))
  have hlt : ξ1 ^ q < ξ2 ^ q :=
    pow_lt_pow_left₀ (lt_trans h1b h2a) (le_of_lt h1pos) (Nat.pos_iff_ne_zero.mp hq)
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hpq : (0 : ℝ) < (p : ℝ) + 1 + (q : ℝ) := by positivity
  have hC : C = 0 := by
    have h : ((p : ℝ) + 1 + (q : ℝ)) * C * (ξ2 ^ q - ξ1 ^ q) = 0 := by linear_combination g2 - g1
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' (ne_of_gt hpq)
      · exact h''
    · exact absurd h' (ne_of_gt (sub_pos.mpr hlt))
  have hB : B = 0 := by
    have h : ((p : ℝ) + 1) * B = 0 := by
      rw [hC] at g1
      linear_combination g1
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (ne_of_gt hp1)
    · exact h'
  refine ⟨?_, hB, hC⟩
  rw [hB, hC] at fa
  linear_combination fa

theorem p536_Tpos (m q : ℕ) (A B C b c : ℝ) (hm : 0 < m) (hq : 0 < q) (hb : 0 < b) (hbc : b < c)
    (fb : A + B * b ^ m + C * b ^ (m + q) = 0) (fc : A + B * c ^ m + C * c ^ (m + q) = 0)
    (hC : 0 < C) : 0 < A ∧ B < 0 := by
  have hc : 0 < c := lt_trans hb hbc
  have hm' : b ^ m < c ^ m := pow_lt_pow_left₀ hbc (le_of_lt hb) (Nat.pos_iff_ne_zero.mp hm)
  have hq' : b ^ q < c ^ q := pow_lt_pow_left₀ hbc (le_of_lt hb) (Nat.pos_iff_ne_zero.mp hq)
  have hn' : b ^ (m + q) < c ^ (m + q) := pow_lt_pow_left₀ hbc (le_of_lt hb) (by omega)
  have hsub : B * (c ^ m - b ^ m) + C * (c ^ (m + q) - b ^ (m + q)) = 0 := by linear_combination fc - fb
  have hB : B < 0 := by
    by_contra hB
    have h1 := mul_nonneg (not_lt.mp hB) (sub_nonneg.mpr (le_of_lt hm'))
    have h2 := mul_pos hC (sub_pos.mpr hn')
    linarith
  have e1 : b ^ m * (B + C * b ^ q) = -A := by linear_combination fb
  have e2 : c ^ m * (B + C * c ^ q) = -A := by linear_combination fc
  have hP : B + C * b ^ q < 0 := by
    by_contra hP
    have hP' : 0 ≤ B + C * b ^ q := not_lt.mp hP
    have hQ : B + C * b ^ q < B + C * c ^ q := by
      have h := mul_lt_mul_of_pos_left hq' hC
      linarith
    have h3 : c ^ m * (B + C * b ^ q) < c ^ m * (B + C * c ^ q) := mul_lt_mul_of_pos_left hQ (pow_pos hc m)
    have h4 : b ^ m * (B + C * b ^ q) ≤ c ^ m * (B + C * b ^ q) := mul_le_mul_of_nonneg_right (le_of_lt hm') hP'
    linarith
  have h5 : b ^ m * (B + C * b ^ q) < 0 := mul_neg_of_pos_of_neg (pow_pos hb m) hP
  exact ⟨by linarith, hB⟩

theorem p536_T (m q : ℕ) (A B C b c : ℝ) (hm : 0 < m) (hq : 0 < q) (hb : 0 < b) (hbc : b < c)
    (fb : A + B * b ^ m + C * b ^ (m + q) = 0) (fc : A + B * c ^ m + C * c ^ (m + q) = 0) :
    (0 < A ∧ B < 0 ∧ 0 < C) ∨ (A < 0 ∧ 0 < B ∧ C < 0) ∨ (A = 0 ∧ B = 0 ∧ C = 0) := by
  rcases lt_trichotomy C 0 with hC | hC | hC
  · have fb' : -A + -B * b ^ m + -C * b ^ (m + q) = 0 := by linear_combination -fb
    have fc' : -A + -B * c ^ m + -C * c ^ (m + q) = 0 := by linear_combination -fc
    have h := p536_Tpos m q (-A) (-B) (-C) b c hm hq hb hbc fb' fc' (by linarith)
    exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2], hC⟩)
  · have hm' : b ^ m < c ^ m := pow_lt_pow_left₀ hbc (le_of_lt hb) (Nat.pos_iff_ne_zero.mp hm)
    have hsub : B * (c ^ m - b ^ m) = 0 := by
      rw [hC] at fb fc
      linear_combination fc - fb
    have hB : B = 0 := (mul_eq_zero.mp hsub).resolve_right (ne_of_gt (sub_pos.mpr hm'))
    refine Or.inr (Or.inr ⟨?_, hB, hC⟩)
    rw [hB, hC] at fb
    linear_combination fb
  · have h := p536_Tpos m q A B C b c hm hq hb hbc fb fc hC
    exact Or.inl ⟨h.1, h.2, hC⟩

theorem p536_sorted (x : Fin 3 → ℝ) (hx : Function.Injective x) :
    ∃ i j k : Fin 3, x i < x j ∧ x j < x k := by
  have h01 : x 0 ≠ x 1 := fun h => absurd (hx h) (by decide)
  have h02 : x 0 ≠ x 2 := fun h => absurd (hx h) (by decide)
  have h12 : x 1 ≠ x 2 := fun h => absurd (hx h) (by decide)
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h02 with b | b <;>
    rcases lt_or_gt_of_ne h12 with c | c
  · exact ⟨0, 1, 2, a, c⟩
  · exact ⟨0, 2, 1, b, c⟩
  · exact absurd (lt_trans (lt_trans a c) b) (lt_irrefl _)
  · exact ⟨2, 0, 1, b, a⟩
  · exact ⟨1, 0, 2, a, b⟩
  · exact absurd (lt_trans (lt_trans c a) b) (lt_irrefl _)
  · exact ⟨1, 2, 0, c, b⟩
  · exact ⟨2, 1, 0, c, a⟩

theorem p536_others : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

theorem p536_cover : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide

theorem p536_nn3 (m q : ℕ) (A B C : ℝ) (x : Fin 3 → ℝ) (hm : 0 < m) (hq : 0 < q)
    (hx : Function.Injective x) (h0 : ∀ j, 0 ≤ x j)
    (hf : ∀ j, A + B * x j ^ m + C * x j ^ (m + q) = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨i, j, k, hij, hjk⟩ := p536_sorted x hx
  exact p536_P m q A B C (x i) (x j) (x k) hm hq (h0 i) hij hjk (hf i) (hf j) (hf k)

theorem p536_c1 (m n : ℕ) (x : Fin 3 → ℝ) (hm : 0 < m) (hmn : m < n) (h0 : ∀ i, 0 ≤ x i)
    (hx : Function.Injective x) : (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)).det ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
  intro hD
  obtain ⟨A, B, C, hne, hf⟩ := (p536_dep m (m + q) x).mp hD
  exact hne (p536_nn3 m q A B C x hm (by omega) hx h0 hf)

theorem p536_evev (m n : ℕ) (x : Fin 3 → ℝ) (hm : 0 < m) (hmn : m < n) (em : Even m) (en : Even n)
    (hx : Function.Injective x) :
    (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)).det = 0 ↔ ∃ i j, i ≠ j ∧ x i = - x j := by
  constructor
  · intro hD
    by_contra hno
    obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
    obtain ⟨A, B, C, hne, hf⟩ := (p536_dep m (m + q) x).mp hD
    have hinj : Function.Injective (fun j : Fin 3 => |x j|) := by
      intro i j hij
      have hij' : |x i| = |x j| := hij
      rcases abs_eq_abs.mp hij' with h | h
      · exact hx h
      · by_contra hne'
        exact hno ⟨i, j, hne', h⟩
    have hf' : ∀ j, A + B * (fun j : Fin 3 => |x j|) j ^ m + C * (fun j : Fin 3 => |x j|) j ^ (m + q) = 0 := by
      intro j
      show A + B * |x j| ^ m + C * |x j| ^ (m + q) = 0
      rw [Even.pow_abs em, Even.pow_abs en]
      exact hf j
    exact hne (p536_nn3 m q A B C (fun j : Fin 3 => |x j|) hm (by omega) hinj (fun j => abs_nonneg (x j)) hf')
  · rintro ⟨i, j, hij, h⟩
    apply Matrix.det_zero_of_column_eq hij
    intro k
    show x i ^ (![0, m, n] k) = x j ^ (![0, m, n] k)
    fin_cases k
    · show x i ^ 0 = x j ^ 0
      rw [pow_zero, pow_zero]
    · show x i ^ m = x j ^ m
      rw [h, Even.neg_pow em]
    · show x i ^ n = x j ^ n
      rw [h, Even.neg_pow en]

theorem p536_oe_core (m q : ℕ) (A B C a b c : ℝ) (hm : 0 < m) (om : Odd m) (oq : Odd q) (hab : a < b)
    (hbc : b < c) (fa : A + B * a ^ m + C * a ^ (m + q) = 0) (fb : A + B * b ^ m + C * b ^ (m + q) = 0)
    (fc : A + B * c ^ m + C * c ^ (m + q) = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hq : 0 < q := by
    rcases oq with ⟨r, hr⟩
    omega
  have en : Even (m + q) := Odd.add_odd om oq
  have key : ∀ t : ℝ, A + B * t ^ m + C * t ^ (m + q) = 0 →
      A + -B * (-t) ^ m + C * (-t) ^ (m + q) = 0 := by
    intro t h
    rw [Odd.neg_pow om, Even.neg_pow en]
    linear_combination h
  rcases le_or_gt 0 a with ha | ha
  · exact p536_P m q A B C a b c hm hq ha hab hbc fa fb fc
  rcases le_or_gt c 0 with hc | hc
  · have h := p536_P m q A (-B) C (-c) (-b) (-a) hm hq (by linarith) (by linarith) (by linarith)
      (key c fc) (key b fb) (key a fa)
    exact ⟨h.1, neg_eq_zero.mp h.2.1, h.2.2⟩
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rcases p536_T m q A (-B) C (-b) (-a) hm hq (by linarith) (by linarith) (key b fb) (key a fa) with
      ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
    · exfalso
      have hB' : 0 < B := by linarith
      have h1 := mul_pos hB' (pow_pos hc m)
      have h2 := mul_pos hC (pow_pos hc (m + q))
      linarith
    · exfalso
      have hB' : B < 0 := by linarith
      have h1 := mul_neg_of_neg_of_pos hB' (pow_pos hc m)
      have h2 := mul_neg_of_neg_of_pos hC (pow_pos hc (m + q))
      linarith
    · exact ⟨hA, neg_eq_zero.mp hB, hC⟩
  · have hA : A = 0 := by
      rw [hb, zero_pow (Nat.pos_iff_ne_zero.mp hm), zero_pow (by omega : m + q ≠ 0)] at fb
      linarith
    have ga : B + C * a ^ q = 0 := by
      have h : a ^ m * (B + C * a ^ q) = 0 := by
        rw [hA] at fa
        linear_combination fa
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m (ne_of_lt ha))
    have gc : B + C * c ^ q = 0 := by
      have h : c ^ m * (B + C * c ^ q) = 0 := by
        rw [hA] at fc
        linear_combination fc
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m (ne_of_gt hc))
    have haq : a ^ q < 0 := Odd.pow_neg oq ha
    have hcq : 0 < c ^ q := pow_pos hc q
    have hC : C = 0 := by
      have h : C * (c ^ q - a ^ q) = 0 := by linear_combination gc - ga
      exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (by linarith))
    refine ⟨hA, ?_, hC⟩
    rw [hC] at ga
    linarith
  · have h1 : a ^ m < 0 := Odd.pow_neg om ha
    have h2 : 0 < a ^ (m + q) := Even.pow_pos en (ne_of_lt ha)
    rcases p536_T m q A B C b c hm hq hb hbc fb fc with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
    · exfalso
      have h3 := mul_pos_of_neg_of_neg hB h1
      have h4 := mul_pos hC h2
      linarith
    · exfalso
      have h3 := mul_neg_of_pos_of_neg hB h1
      have h4 := mul_neg_of_neg_of_pos hC h2
      linarith
    · exact ⟨hA, hB, hC⟩

theorem p536_odev (m n : ℕ) (x : Fin 3 → ℝ) (hm : 0 < m) (hmn : m < n) (om : Odd m) (en : Even n)
    (hx : Function.Injective x) : (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)).det ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
  have oq : Odd q := by
    rcases om with ⟨r, hr⟩
    rcases en with ⟨s, hs⟩
    exact ⟨s - r - 1, by omega⟩
  intro hD
  obtain ⟨A, B, C, hne, hf⟩ := (p536_dep m (m + q) x).mp hD
  obtain ⟨i, j, k, hij, hjk⟩ := p536_sorted x hx
  exact hne (p536_oe_core m q A B C (x i) (x j) (x k) hm om oq hij hjk (hf i) (hf j) (hf k))

theorem p536_neg (m n : ℕ) (x : Fin 3 → ℝ) (hm : 0 < m) (hmn : m < n) (on : Odd n)
    (hneg : ∀ i, x i < 0) (hx : Function.Injective x) :
    (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)).det ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
  intro hD
  obtain ⟨A, B, C, hne, hf⟩ := (p536_dep m (m + q) x).mp hD
  have hinj : Function.Injective (fun j : Fin 3 => - x j) := by
    intro i j hij
    have hij' : - x i = - x j := hij
    exact hx (neg_inj.mp hij')
  have hnn : ∀ j, 0 ≤ (fun j : Fin 3 => - x j) j := by
    intro j
    show 0 ≤ - x j
    linarith [hneg j]
  rcases Nat.even_or_odd m with em | om
  · have hf' : ∀ j, A + B * (fun j : Fin 3 => - x j) j ^ m + -C * (fun j : Fin 3 => - x j) j ^ (m + q) = 0 := by
      intro j
      show A + B * (- x j) ^ m + -C * (- x j) ^ (m + q) = 0
      rw [Even.neg_pow em, Odd.neg_pow on]
      linear_combination hf j
    have h := p536_nn3 m q A B (-C) (fun j : Fin 3 => - x j) hm (by omega) hinj hnn hf'
    exact hne ⟨h.1, h.2.1, neg_eq_zero.mp h.2.2⟩
  · have hf' : ∀ j, A + -B * (fun j : Fin 3 => - x j) j ^ m + -C * (fun j : Fin 3 => - x j) j ^ (m + q) = 0 := by
      intro j
      show A + -B * (- x j) ^ m + -C * (- x j) ^ (m + q) = 0
      rw [Odd.neg_pow om, Odd.neg_pow on]
      linear_combination hf j
    have h := p536_nn3 m q A (-B) (-C) (fun j : Fin 3 => - x j) hm (by omega) hinj hnn hf'
    exact hne ⟨h.1, neg_eq_zero.mp h.2.1, neg_eq_zero.mp h.2.2⟩

theorem p536_zero (m n : ℕ) (x : Fin 3 → ℝ) (hm : 0 < m) (hmn : m < n) (on : Odd n)
    (hx : Function.Injective x) (k : Fin 3) (hk : x k = 0) :
    (Matrix.of fun i j : Fin 3 => x j ^ (![0, m, n] i)).det = 0 ↔
      Odd m ∧ ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i = - x j := by
  obtain ⟨q, rfl⟩ : ∃ q, n = m + q := ⟨n - m, by omega⟩
  have hq : 0 < q := by omega
  rw [p536_dep]
  constructor
  · rintro ⟨A, B, C, hne, hf⟩
    have hA : A = 0 := by
      have h := hf k
      rw [hk, zero_pow (Nat.pos_iff_ne_zero.mp hm), zero_pow (by omega : m + q ≠ 0)] at h
      linarith
    obtain ⟨i, j, hij, hik, hjk⟩ := p536_others k
    have hxi : x i ≠ 0 := fun h => hik (hx (h.trans hk.symm))
    have hxj : x j ≠ 0 := fun h => hjk (hx (h.trans hk.symm))
    have gi : B + C * x i ^ q = 0 := by
      have h : x i ^ m * (B + C * x i ^ q) = 0 := by
        have h' := hf i
        rw [hA] at h'
        linear_combination h'
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m hxi)
    have gj : B + C * x j ^ q = 0 := by
      have h : x j ^ m * (B + C * x j ^ q) = 0 := by
        have h' := hf j
        rw [hA] at h'
        linear_combination h'
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m hxj)
    have hC : C ≠ 0 := by
      intro hC
      rw [hC] at gi
      exact hne ⟨hA, by linarith, hC⟩
    have hpow : x i ^ q = x j ^ q := by
      have h : C * (x i ^ q - x j ^ q) = 0 := by linear_combination gi - gj
      have h' := (mul_eq_zero.mp h).resolve_left hC
      linarith
    rcases (pow_eq_pow_iff_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)).mp hpow with h | ⟨h, eq⟩
    · exact absurd (hx h) hij
    · refine ⟨?_, i, j, hij, hik, hjk, h⟩
      rcases on with ⟨r, hr⟩
      rcases eq with ⟨s, hs⟩
      exact ⟨r - s, by omega⟩
  · rintro ⟨om, i, j, hij, hik, hjk, h⟩
    have eq : Even q := by
      rcases on with ⟨r, hr⟩
      rcases om with ⟨s, hs⟩
      exact ⟨r - s, by omega⟩
    refine ⟨0, -(x i ^ q), 1, fun h' => one_ne_zero h'.2.2, fun l => ?_⟩
    rcases p536_cover i j k l hij hik hjk with hl | hl | hl
    · rw [hl]
      ring
    · rw [hl, h, Even.neg_pow eq]
      ring
    · rw [hl, hk, zero_pow (Nat.pos_iff_ne_zero.mp hm), zero_pow (by omega : m + q ≠ 0)]
      ring

theorem p536_mixE (m q : ℕ) (A B C a : ℝ) (hm : 0 < m) (em : Even m) (on : Odd (m + q)) (hA : 0 < A)
    (hB : B < 0) (hC : 0 < C) (ha : 0 < a) (fa : A + B * a ^ m + C * a ^ (m + q) = 0) :
    (∃! t : ℝ, t < 0 ∧ A + B * t ^ m + C * t ^ (m + q) = 0) ∧
      ∀ t : ℝ, t < 0 → A + B * t ^ m + C * t ^ (m + q) = 0 → -a < t := by
  have mono : ∀ s t : ℝ, s < t → t ≤ 0 →
      A + B * s ^ m + C * s ^ (m + q) < A + B * t ^ m + C * t ^ (m + q) := by
    intro s t hst ht
    have h1 : s ^ (m + q) < t ^ (m + q) := Odd.strictMono_pow on hst
    have h2 : t ^ m < s ^ m := by
      have h : (-t) ^ m < (-s) ^ m :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.pos_iff_ne_zero.mp hm)
      rw [Even.neg_pow em, Even.neg_pow em] at h
      exact h
    have h3 := mul_lt_mul_of_pos_left h1 hC
    have h4 := mul_lt_mul_of_neg_left h2 hB
    linarith
  have hGa : A + B * (-a) ^ m + C * (-a) ^ (m + q) < 0 := by
    rw [Even.neg_pow em, Odd.neg_pow on]
    have h := mul_pos hC (pow_pos ha (m + q))
    linarith
  have hG0 : A + B * (0 : ℝ) ^ m + C * (0 : ℝ) ^ (m + q) = A := by
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hm), zero_pow (by omega : m + q ≠ 0)]
    ring
  have loc : ∀ t : ℝ, t < 0 → A + B * t ^ m + C * t ^ (m + q) = 0 → -a < t := by
    intro t ht h0
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.mp hcon) with h | h
    · rw [h] at h0
      linarith
    · have h' := mono t (-a) h (by linarith)
      linarith
  have hcont : Continuous (fun t : ℝ => A + B * t ^ m + C * t ^ (m + q)) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => A + B * t ^ m + C * t ^ (m + q)) (-a))
      ((fun t : ℝ => A + B * t ^ m + C * t ^ (m + q)) 0) := by
    constructor
    · exact le_of_lt hGa
    · show 0 ≤ A + B * (0 : ℝ) ^ m + C * (0 : ℝ) ^ (m + q)
      rw [hG0]
      exact le_of_lt hA
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Icc (a := -a) (b := 0) (by linarith)
    (f := fun t : ℝ => A + B * t ^ m + C * t ^ (m + q)) hcont.continuousOn hmem
  have ht' : A + B * t ^ m + C * t ^ (m + q) = 0 := ht
  have htneg : t < 0 := by
    rcases eq_or_lt_of_le ht2 with h | h
    · rw [h, hG0] at ht'
      linarith
    · exact h
  refine ⟨⟨t, ⟨htneg, ht'⟩, ?_⟩, loc⟩
  rintro s ⟨hs, hs0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' := mono s t h (le_of_lt htneg)
    linarith
  · have h' := mono t s h (le_of_lt hs)
    linarith

theorem p536_mixO (m q : ℕ) (A B C b : ℝ) (hm : 0 < m) (hq : 0 < q) (om : Odd m) (on : Odd (m + q))
    (hA : 0 < A) (hB : B < 0) (hC : 0 < C) (hb : 0 < b) (fb : A + B * b ^ m + C * b ^ (m + q) = 0) :
    (∃! t : ℝ, t < 0 ∧ A + B * t ^ m + C * t ^ (m + q) = 0) ∧
      ∀ t : ℝ, t < 0 → A + B * t ^ m + C * t ^ (m + q) = 0 → t < -b := by
  have key : ∀ τ : ℝ, A + B * (-τ) ^ m + C * (-τ) ^ (m + q) = A - τ ^ m * (B + C * τ ^ q) := by
    intro τ
    rw [Odd.neg_pow om, Odd.neg_pow on]
    ring
  have toH : ∀ t : ℝ, A + B * t ^ m + C * t ^ (m + q) = 0 → (-t) ^ m * (B + C * (-t) ^ q) = A := by
    intro t h
    have h' := key (-t)
    rw [neg_neg] at h'
    linarith
  have hHb : b ^ m * (B + C * b ^ q) = -A := by linear_combination fb
  have pos : ∀ τ : ℝ, 0 < τ → τ ^ m * (B + C * τ ^ q) = A → 0 < B + C * τ ^ q := by
    intro τ hτ h
    by_contra hcon
    have h1 := mul_nonneg (le_of_lt (pow_pos hτ m)) (neg_nonneg.mpr (not_lt.mp hcon))
    linarith
  have Hmono : ∀ σ τ : ℝ, 0 < σ → σ < τ → 0 < B + C * σ ^ q →
      σ ^ m * (B + C * σ ^ q) < τ ^ m * (B + C * τ ^ q) := by
    intro σ τ hσ hst hp
    have h1 : σ ^ q < τ ^ q := pow_lt_pow_left₀ hst (le_of_lt hσ) (Nat.pos_iff_ne_zero.mp hq)
    have h2 : σ ^ m < τ ^ m := pow_lt_pow_left₀ hst (le_of_lt hσ) (Nat.pos_iff_ne_zero.mp hm)
    have h3 : B + C * σ ^ q < B + C * τ ^ q := by
      have h := mul_lt_mul_of_pos_left h1 hC
      linarith
    have h4 : σ ^ m * (B + C * σ ^ q) < τ ^ m * (B + C * σ ^ q) := mul_lt_mul_of_pos_right h2 hp
    have h5 : τ ^ m * (B + C * σ ^ q) < τ ^ m * (B + C * τ ^ q) :=
      mul_lt_mul_of_pos_left h3 (pow_pos (lt_trans hσ hst) m)
    exact lt_trans h4 h5
  have locH : ∀ τ : ℝ, 0 < τ → τ ^ m * (B + C * τ ^ q) = A → b < τ := by
    intro τ hτ h
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.mp hcon) with h' | h'
    · rw [h'] at h
      linarith
    · have h1 := Hmono τ b hτ h' (pos τ hτ h)
      linarith
  have loc : ∀ t : ℝ, t < 0 → A + B * t ^ m + C * t ^ (m + q) = 0 → t < -b := by
    intro t ht h0
    have h1 := locH (-t) (by linarith) (toH t h0)
    linarith
  have hr : C * ((A + 1 - B) / C) = A + 1 - B := by
    field_simp
  have hrpos : 0 < (A + 1 - B) / C := div_pos (by linarith) hC
  have hT1 : (1 : ℝ) ≤ b + 1 + (A + 1 - B) / C := by linarith
  have hTq : b + 1 + (A + 1 - B) / C ≤ (b + 1 + (A + 1 - B) / C) ^ q :=
    le_self_pow₀ hT1 (Nat.pos_iff_ne_zero.mp hq)
  have hTm : (1 : ℝ) ≤ (b + 1 + (A + 1 - B) / C) ^ m := one_le_pow₀ hT1
  have hfac : A + 1 ≤ B + C * (b + 1 + (A + 1 - B) / C) ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hTq (le_of_lt hC)
    have h2 := mul_pos hC hb
    have h3 : C * (b + 1 + (A + 1 - B) / C) = C * b + C + C * ((A + 1 - B) / C) := by ring
    linarith
  have hHT : A ≤ (b + 1 + (A + 1 - B) / C) ^ m * (B + C * (b + 1 + (A + 1 - B) / C) ^ q) := by
    have h1 := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ B + C * (b + 1 + (A + 1 - B) / C) ^ q) hTm
    linarith
  have hcont : Continuous (fun τ : ℝ => τ ^ m * (B + C * τ ^ q)) := by fun_prop
  have hmem : A ∈ Set.Icc ((fun τ : ℝ => τ ^ m * (B + C * τ ^ q)) b)
      ((fun τ : ℝ => τ ^ m * (B + C * τ ^ q)) (b + 1 + (A + 1 - B) / C)) := by
    constructor
    · show b ^ m * (B + C * b ^ q) ≤ A
      linarith
    · exact hHT
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ⟩ := intermediate_value_Icc (a := b) (b := b + 1 + (A + 1 - B) / C)
    (by linarith) (f := fun τ : ℝ => τ ^ m * (B + C * τ ^ q)) hcont.continuousOn hmem
  have hτ' : τ ^ m * (B + C * τ ^ q) = A := hτ
  have hτpos : 0 < τ := lt_of_lt_of_le hb hτ1
  have hroot : A + B * (-τ) ^ m + C * (-τ) ^ (m + q) = 0 := by
    rw [key τ, hτ']
    ring
  refine ⟨⟨-τ, ⟨by linarith, hroot⟩, ?_⟩, loc⟩
  rintro s ⟨hs, hs0⟩
  have hs' := toH s hs0
  have hspos : 0 < -s := by linarith
  by_contra hne
  have hne' : -s ≠ τ := fun h => hne (by linarith)
  rcases lt_or_gt_of_ne hne' with h | h
  · have h1 := Hmono (-s) τ hspos h (pos (-s) hspos hs')
    linarith
  · have h1 := Hmono τ (-s) hτpos h (pos τ hτpos hτ')
    linarith

end Mo73260Corrected

open OMA.S_mo_73260 Mo73260Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_73260.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ hm hmn x hpos hx
    exact p536_c1 m₁ m₂ x hm hmn (fun i => le_of_lt (hpos i)) hx
  · intro m₁ m₂ hm hmn x hx
    refine ⟨fun en => ?_, fun on hneg => p536_neg m₁ m₂ x hm hmn on hneg hx,
      fun on k hk => p536_zero m₁ m₂ x hm hmn on hx k hk⟩
    rcases Nat.even_or_odd m₁ with em | om
    · rw [p536_evev m₁ m₂ x hm hmn em en hx]
      exact ⟨fun h => ⟨em, h⟩, fun h => h.2⟩
    · constructor
      · intro h
        exact absurd h (p536_odev m₁ m₂ x hm hmn om en hx)
      · rintro ⟨em, _⟩
        exact absurd em (Nat.not_even_iff_odd.mpr om)
  · intro m₁ m₂ hm hmn on a b ha hab
    obtain ⟨q, rfl⟩ : ∃ q, m₂ = m₁ + q := ⟨m₂ - m₁, by omega⟩
    have hq : 0 < q := by omega
    have hb : 0 < b := lt_trans ha hab
    have hm' : a ^ m₁ < b ^ m₁ := pow_lt_pow_left₀ hab (le_of_lt ha) (Nat.pos_iff_ne_zero.mp hm)
    have hq' : a ^ q < b ^ q := pow_lt_pow_left₀ hab (le_of_lt ha) (Nat.pos_iff_ne_zero.mp hq)
    have hn' : a ^ (m₁ + q) < b ^ (m₁ + q) := pow_lt_pow_left₀ hab (le_of_lt ha) (by omega)
    have hC : 0 < b ^ m₁ - a ^ m₁ := sub_pos.mpr hm'
    have hB : -(b ^ (m₁ + q) - a ^ (m₁ + q)) < 0 := by linarith
    have hA : 0 < a ^ m₁ * b ^ (m₁ + q) - b ^ m₁ * a ^ (m₁ + q) := by
      have h1 := mul_pos (mul_pos (pow_pos ha m₁) (pow_pos hb m₁)) (sub_pos.mpr hq')
      have h2 : a ^ m₁ * b ^ (m₁ + q) - b ^ m₁ * a ^ (m₁ + q) = a ^ m₁ * b ^ m₁ * (b ^ q - a ^ q) := by ring
      rw [h2]
      exact h1
    have fa : (a ^ m₁ * b ^ (m₁ + q) - b ^ m₁ * a ^ (m₁ + q)) + (-(b ^ (m₁ + q) - a ^ (m₁ + q))) * a ^ m₁
        + (b ^ m₁ - a ^ m₁) * a ^ (m₁ + q) = 0 := by ring
    have fb : (a ^ m₁ * b ^ (m₁ + q) - b ^ m₁ * a ^ (m₁ + q)) + (-(b ^ (m₁ + q) - a ^ (m₁ + q))) * b ^ m₁
        + (b ^ m₁ - a ^ m₁) * b ^ (m₁ + q) = 0 := by ring
    simp only [p536_det3]
    rcases Nat.even_or_odd m₁ with em | om
    · obtain ⟨hu, hloc⟩ := p536_mixE m₁ q _ _ _ a hm em on hA hB hC ha fa
      exact ⟨hu, fun t ht h0 => ⟨fun _ => hloc t ht h0, fun om => absurd em (Nat.not_even_iff_odd.mpr om)⟩⟩
    · obtain ⟨hu, hloc⟩ := p536_mixO m₁ q _ _ _ b hm hq om on hA hB hC hb fb
      exact ⟨hu, fun t ht h0 => ⟨fun em => absurd em (Nat.not_even_iff_odd.mpr om), fun _ => hloc t ht h0⟩⟩
