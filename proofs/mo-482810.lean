import OMAStatements.S_mo_482810

import Mathlib

/-!
# Packing: the exact value for a ball of radius below sqrt 2

The exact value is from a comment by ckpxgfnksd-max in issue 236312.
Necessity: the scaled centres have pairwise negative inner products; 0 ≤ |Σ y|² gives m (2 - s²) ≤ 2, and
vectors with pairwise negative inner products satisfy no nontrivial linear relation with a zero coefficient
(replace the coefficients by their absolute values), which gives m ≤ d + 1.
Sufficiency: an explicit regular simplex, y_j = sqrt 2 e_j - κ 1 for j < m - 1 and y_{m-1} = δ 1 on the first
m - 1 coordinates, with |y_j|² = 2 - 2/m and |y_j - y_l|² = 4.
Grid equivalence: rounding towards zero costs at most 8 / (k + 1) per coordinate; conversely compactness of
the tuples of points of the unit ball. Second-moment bound: Σ_{j,l} (u_j - u_l)² ≤ 2 m Σ u_j².
-/

namespace Mo482810Corrected
open OMA.S_mo_482810

-- MODULE 1: feasible implies every grid test (rounding towards zero)
theorem p452_round_nonneg (t : ℝ) (k : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ ((k + 1 : ℕ) : ℤ) ∧ 0 ≤ (z : ℝ) / ((k : ℝ) + 1) ∧ (z : ℝ) / ((k : ℝ) + 1) ≤ t ∧
      t - (z : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfl := Int.floor_le (((k : ℝ) + 1) * t)
  have hlt := Int.lt_floor_add_one (((k : ℝ) + 1) * t)
  have hz0 : 0 ≤ ⌊((k : ℝ) + 1) * t⌋ := Int.floor_nonneg.mpr (by positivity)
  have hz0' : (0 : ℝ) ≤ (⌊((k : ℝ) + 1) * t⌋ : ℝ) := by exact_mod_cast hz0
  refine ⟨⌊((k : ℝ) + 1) * t⌋, hz0, ?_, by positivity, ?_, ?_⟩
  · have h2 : (⌊((k : ℝ) + 1) * t⌋ : ℝ) ≤ (((k + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h2
  · rw [div_le_iff₀ hN]
    linarith
  · rw [← sub_nonneg]
    have h3 : 1 / ((k : ℝ) + 1) - (t - (⌊((k : ℝ) + 1) * t⌋ : ℝ) / ((k : ℝ) + 1)) =
        ((⌊((k : ℝ) + 1) * t⌋ : ℝ) + 1 - ((k : ℝ) + 1) * t) / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [h3]
    apply div_nonneg _ hN.le
    linarith

theorem p452_round (t : ℝ) (k : ℕ) (h : |t| ≤ 1) :
    ∃ z : ℤ, |z| ≤ ((k + 1 : ℕ) : ℤ) ∧ ((z : ℝ) / ((k : ℝ) + 1)) ^ 2 ≤ t ^ 2 ∧
      |t - (z : ℝ) / ((k : ℝ) + 1)| ≤ 1 / ((k : ℝ) + 1) := by
  have hN : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rcases abs_le.mp h with ⟨hl, hu⟩
  rcases le_total 0 t with h0 | h0
  · obtain ⟨z, a1, a2, a3, a4, a5⟩ := p452_round_nonneg t k h0 hu
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg a1]
      exact a2
    · exact pow_le_pow_left₀ a3 a4 2
    · rw [abs_of_nonneg (by linarith)]
      exact a5
  · obtain ⟨z, a1, a2, a3, a4, a5⟩ := p452_round_nonneg (-t) k (by linarith) (by linarith)
    refine ⟨-z, ?_, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg a1]
      exact a2
    · have e : (((-z : ℤ) : ℝ) / ((k : ℝ) + 1)) ^ 2 = ((z : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
        push_cast
        ring
      have e2 : t ^ 2 = (-t) ^ 2 := by ring
      rw [e, e2]
      exact pow_le_pow_left₀ a3 a4 2
    · have e : t - ((-z : ℤ) : ℝ) / ((k : ℝ) + 1) = -(-t - (z : ℝ) / ((k : ℝ) + 1)) := by
        push_cast
        ring
      rw [e, abs_neg, abs_of_nonneg (by linarith)]
      exact a5

theorem p452_scal (t1 t2 p1 p2 e : ℝ) (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) (g1 : p1 ^ 2 ≤ t1 ^ 2) (g2 : p2 ^ 2 ≤ t2 ^ 2)
    (e1 : |t1 - p1| ≤ e) (e2 : |t2 - p2| ≤ e) : (t1 - t2) ^ 2 ≤ (p1 - p2) ^ 2 + 8 * e := by
  have q1 : |p1| ≤ 1 := (sq_le_sq.mp g1).trans h1
  have q2 : |p2| ≤ 1 := (sq_le_sq.mp g2).trans h2
  have he : 0 ≤ e := (abs_nonneg _).trans e1
  have ha : |(t1 - t2) - (p1 - p2)| ≤ 2 * e := by
    have e3 : (t1 - t2) - (p1 - p2) = (t1 - p1) - (t2 - p2) := by ring
    rw [e3]
    calc |(t1 - p1) - (t2 - p2)| ≤ |t1 - p1| + |t2 - p2| := abs_sub _ _
      _ ≤ 2 * e := by linarith
  have hb : |(t1 - t2) + (p1 - p2)| ≤ 4 := by
    rcases abs_le.mp h1 with ⟨_, _⟩
    rcases abs_le.mp h2 with ⟨_, _⟩
    rcases abs_le.mp q1 with ⟨_, _⟩
    rcases abs_le.mp q2 with ⟨_, _⟩
    rw [abs_le]
    constructor <;> linarith
  have hc : (t1 - t2) ^ 2 - (p1 - p2) ^ 2 = ((t1 - t2) - (p1 - p2)) * ((t1 - t2) + (p1 - p2)) := by ring
  have hd : ((t1 - t2) - (p1 - p2)) * ((t1 - t2) + (p1 - p2)) ≤ 2 * e * 4 := by
    calc ((t1 - t2) - (p1 - p2)) * ((t1 - t2) + (p1 - p2))
        ≤ |((t1 - t2) - (p1 - p2)) * ((t1 - t2) + (p1 - p2))| := le_abs_self _
      _ = |(t1 - t2) - (p1 - p2)| * |(t1 - t2) + (p1 - p2)| := abs_mul _ _
      _ ≤ 2 * e * 4 := mul_le_mul ha hb (abs_nonneg _) (by linarith)
  linarith

theorem p452_coord {d : ℕ} (x : Fin d → ℝ) (h : lengthsq x ≤ 1) (i : Fin d) : |x i| ≤ 1 := by
  have h1 : (x i) ^ 2 ≤ lengthsq x :=
    Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
  exact (sq_le_one_iff_abs_le_one (x i)).mp (h1.trans h)

theorem p452_fwd {d : ℕ} (a : Fin d → ℝ) (m : ℕ) (hf : feasible a m) (k : ℕ) : grid a m k := by
  obtain ⟨x, hx1, hx2⟩ := hf
  have hc : ∀ j i, |x j i| ≤ 1 := fun j i => p452_coord (x j) (hx1 j) i
  choose z hz1 hz2 hz3 using fun j i => p452_round (x j i) k (hc j i)
  refine ⟨z, hz1, ?_, ?_⟩
  · intro j
    refine le_trans ?_ (hx1 j)
    exact Finset.sum_le_sum (fun i _ => hz2 j i)
  · intro j l hjl
    refine le_trans (hx2 j l hjl) ?_
    have e : dsq a (decode k (z j)) (decode k (z l)) + 8 * lengthsq a / ((k : ℝ) + 1) =
        ∑ i, ((a i) ^ 2 * (decode k (z j) i - decode k (z l) i) ^ 2 + (a i) ^ 2 * (8 * (1 / ((k : ℝ) + 1)))) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      unfold dsq lengthsq
      ring
    rw [e]
    unfold dsq
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := p452_scal (x j i) (x l i) (decode k (z j) i) (decode k (z l) i) (1 / ((k : ℝ) + 1)) (hc j i) (hc l i)
      (hz2 j i) (hz2 l i) (hz3 j i) (hz3 l i)
    have ha := sq_nonneg (a i)
    nlinarith

-- MODULE 2: all grid tests imply feasible (compactness)
theorem p452_compact (d m : ℕ) : IsCompact {x : Fin m → Fin d → ℝ | ∀ j, lengthsq (x j) ≤ 1} := by
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin m => Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  refine hbox.of_isClosed_subset ?_ ?_
  · have e : {x : Fin m → Fin d → ℝ | ∀ j, lengthsq (x j) ≤ 1} = ⋂ j, {x : Fin m → Fin d → ℝ | lengthsq (x j) ≤ 1} := by
      ext x
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    refine isClosed_iInter (fun j => ?_)
    refine isClosed_le ?_ continuous_const
    unfold lengthsq
    fun_prop
  · intro x hx j _ i _
    exact abs_le.mp (p452_coord (x j) (hx j) i)

theorem p452_lim {d m : ℕ} (a : Fin d → ℝ) (j l : Fin m) (X : Fin m → Fin d → ℝ) (xs : ℕ → Fin m → Fin d → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hlim : Filter.Tendsto (xs ∘ φ) Filter.atTop (nhds X))
    (h : ∀ k : ℕ, 4 ≤ dsq a (xs k j) (xs k l) + 8 * lengthsq a / ((k : ℝ) + 1)) : 4 ≤ dsq a (X j) (X l) := by
  have hcont : Continuous (fun x : Fin m → Fin d → ℝ => dsq a (x j) (x l)) := by
    unfold dsq
    fun_prop
  have h1 : Filter.Tendsto ((fun x : Fin m → Fin d → ℝ => dsq a (x j) (x l)) ∘ (xs ∘ φ)) Filter.atTop
      (nhds (dsq a (X j) (X l))) := (hcont.tendsto X).comp hlim
  have h2 : Filter.Tendsto (fun n : ℕ => 8 * lengthsq a * (1 / (((φ n : ℕ) : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto ((fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ φ) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h4 := h3.const_mul (8 * lengthsq a)
    rw [mul_zero] at h4
    exact h4
  have h5 := h1.add h2
  rw [add_zero] at h5
  refine ge_of_tendsto' h5 (fun n => ?_)
  have hn := h (φ n)
  simp only [Function.comp_apply]
  rw [mul_one_div]
  exact hn

theorem p452_bwd {d : ℕ} (a : Fin d → ℝ) (m : ℕ) (hg : ∀ k, grid a m k) : feasible a m := by
  choose z hz1 hz2 hz3 using hg
  have hmem : ∀ k : ℕ, (fun j => decode k (z k j)) ∈ {x : Fin m → Fin d → ℝ | ∀ j, lengthsq (x j) ≤ 1} :=
    fun k j => hz2 k j
  obtain ⟨X, hX, φ, hφ, hlim⟩ := (p452_compact d m).tendsto_subseq hmem
  exact ⟨X, hX, fun j l hjl => p452_lim a j l X _ φ hφ hlim (fun k => hz3 k j l hjl)⟩

-- MODULE 3: the second-moment bound
theorem p452_pair (m : ℕ) (u : Fin m → ℝ) : ∑ j, ∑ l, (u j - u l) ^ 2 ≤ 2 * (m : ℝ) * ∑ j, (u j) ^ 2 := by
  have h : ∑ j, ∑ l, (u j - u l) ^ 2 = 2 * (m : ℝ) * ∑ j, (u j) ^ 2 - 2 * (∑ j, u j) ^ 2 := by
    have e : ∀ j l, (u j - u l) ^ 2 = (u j) ^ 2 + (u l) ^ 2 - 2 * (u j * u l) := fun j l => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [h]
  nlinarith [sq_nonneg (∑ j, u j)]

theorem p452_mom {d : ℕ} (a : Fin d → ℝ) (m : ℕ) (R : ℝ) (hR : ∀ i, |a i| ≤ R) (hf : feasible a m) :
    (m : ℝ) * (2 - R ^ 2) ≤ 2 := by
  obtain ⟨x, hx1, hx2⟩ := hf
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    norm_num
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
  have hup : ∑ j, ∑ l, dsq a (x j) (x l) ≤ 2 * (m : ℝ) * ((m : ℝ) * R ^ 2) := by
    have e : ∑ j, ∑ l, dsq a (x j) (x l) = ∑ i, (a i) ^ 2 * ∑ j, ∑ l, (x j i - x l i) ^ 2 := by
      unfold dsq
      calc ∑ j, ∑ l, ∑ i, (a i) ^ 2 * (x j i - x l i) ^ 2
          = ∑ j, ∑ i, ∑ l, (a i) ^ 2 * (x j i - x l i) ^ 2 := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
        _ = ∑ i, ∑ j, ∑ l, (a i) ^ 2 * (x j i - x l i) ^ 2 := Finset.sum_comm
        _ = ∑ i, (a i) ^ 2 * ∑ j, ∑ l, (x j i - x l i) ^ 2 := by simp only [Finset.mul_sum]
    have b1 : ∑ i, (a i) ^ 2 * ∑ j, ∑ l, (x j i - x l i) ^ 2 ≤ ∑ i, R ^ 2 * (2 * (m : ℝ) * ∑ j, (x j i) ^ 2) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have ha : (a i) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR i) 2
      exact mul_le_mul ha (p452_pair m (fun j => x j i))
        (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => sq_nonneg _))) (sq_nonneg R)
    have b2 : ∑ i, R ^ 2 * (2 * (m : ℝ) * ∑ j, (x j i) ^ 2) = R ^ 2 * (2 * (m : ℝ) * ∑ j, lengthsq (x j)) := by
      unfold lengthsq
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have b3 : ∑ j, lengthsq (x j) ≤ (m : ℝ) := by
      have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hx1 j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      exact h
    rw [e]
    refine b1.trans ?_
    rw [b2]
    have hR2 := sq_nonneg R
    nlinarith [mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ R ^ 2 * (2 * (m : ℝ)))]
  have hlow : ∑ j : Fin m, ∑ l : Fin m, (if j = l then (0 : ℝ) else 4) ≤ ∑ j, ∑ l, dsq a (x j) (x l) := by
    refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => ?_))
    split_ifs with h
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact hx2 j l h
  have hcount : ∑ j : Fin m, ∑ l : Fin m, (if j = l then (0 : ℝ) else 4) = 4 * (m : ℝ) * ((m : ℝ) - 1) := by
    have h1 : ∀ j : Fin m, ∑ l : Fin m, (if j = l then (0 : ℝ) else 4) = 4 * ((m : ℝ) - 1) := by
      intro j
      have e : ∀ l : Fin m, (if j = l then (0 : ℝ) else 4) = 4 - (if j = l then 4 else 0) := fun l => by
        split_ifs <;> norm_num
      simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hcount] at hlow
  have h := hlow.trans hup
  by_contra hc
  have hc' := not_le.mp hc
  have hp := mul_pos (by linarith : (0 : ℝ) < (m : ℝ)) (sub_pos.mpr hc')
  nlinarith

-- MODULE 4: pairwise negative inner products force m ≤ d + 1
theorem p452_neg {d m : ℕ} (x : Fin m → Fin d → ℝ) (hG : ∀ j l, j ≠ l → ∑ i, x j i * x l i < 0)
    (c : Fin m → ℝ) (hc : ∀ i, ∑ j, c j * x j i = 0) (l0 : Fin m) (hl0 : c l0 = 0) : c = 0 := by
  have exp : ∀ b : Fin m → ℝ, ∑ i, (∑ j, b j * x j i) ^ 2 = ∑ j, ∑ l, b j * b l * ∑ i, x j i * x l i := by
    intro b
    calc ∑ i, (∑ j, b j * x j i) ^ 2
        = ∑ i, ∑ j, ∑ l, (b j * x j i) * (b l * x l i) :=
          Finset.sum_congr rfl (fun i _ => by rw [sq, Finset.sum_mul_sum])
      _ = ∑ j, ∑ i, ∑ l, (b j * x j i) * (b l * x l i) := Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ i, (b j * x j i) * (b l * x l i) := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ j, ∑ l, b j * b l * ∑ i, x j i * x l i :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)))
  have h1 : ∑ i, (∑ j, |c j| * x j i) ^ 2 ≤ 0 := by
    rw [exp]
    have h0 : ∑ j, ∑ l, c j * c l * ∑ i, x j i * x l i = 0 := by
      rw [← exp]
      exact Finset.sum_eq_zero (fun i _ => by rw [hc i]; ring)
    rw [← h0]
    refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => ?_))
    by_cases hjl : j = l
    · subst hjl
      rw [abs_mul_abs_self]
    · have hneg := hG j l hjl
      have hab : c j * c l ≤ |c j| * |c l| := by
        rw [← abs_mul]
        exact le_abs_self _
      nlinarith
  have h2 : ∀ i, ∑ j, |c j| * x j i = 0 := by
    intro i
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (∑ j, |c j| * x j i) ^ 2 := fun i _ => sq_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h1 (Finset.sum_nonneg hnn)) i
      (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).mp hz
  have h3 : ∑ j, |c j| * ∑ i, x j i * x l0 i = 0 := by
    have e : ∑ j, |c j| * ∑ i, x j i * x l0 i = ∑ i, (∑ j, |c j| * x j i) * x l0 i := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [e]
    exact Finset.sum_eq_zero (fun i _ => by rw [h2 i, zero_mul])
  have h4 : ∀ j ∈ (Finset.univ : Finset (Fin m)), |c j| * ∑ i, x j i * x l0 i ≤ 0 := by
    intro j _
    by_cases hj : j = l0
    · rw [hj, hl0, abs_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hG j l0 hj).le
  have h5 := (Finset.sum_eq_zero_iff_of_nonpos h4).mp h3
  funext j
  by_cases hj : j = l0
  · rw [hj, hl0]
    rfl
  · have h6 := h5 j (Finset.mem_univ j)
    have hneg := hG j l0 hj
    rcases mul_eq_zero.mp h6 with h | h
    · exact abs_eq_zero.mp h
    · exact absurd h hneg.ne

theorem p452_card {d : ℕ} (s : ℝ) (m : ℕ) (hs1 : 1 ≤ s) (hs2 : s ^ 2 < 2)
    (hf : feasible (fun _ : Fin d => s) m) : m ≤ d + 1 := by
  obtain ⟨x, hx1, hx2⟩ := hf
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · omega
  have hG : ∀ j l, j ≠ l → ∑ i, x j i * x l i < 0 := by
    intro j l hjl
    have h := hx2 j l hjl
    have e : dsq (fun _ : Fin d => s) (x j) (x l) =
        ∑ i, (s ^ 2 * (x j i) ^ 2 + s ^ 2 * (x l i) ^ 2 - 2 * s ^ 2 * (x j i * x l i)) := by
      unfold dsq
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at e
    have a1 := hx1 j
    have a2 := hx1 l
    unfold lengthsq at a1 a2
    have hs : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    rw [e] at h
    by_contra hcon
    have hG0 := not_lt.mp hcon
    have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ s ^ 2)
    have b2 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ s ^ 2)
    have b3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * s ^ 2) hG0
    linarith
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun := fun c => (fun i => ∑ j, c j * x j i, c ⟨0, hpos⟩)
      map_add' := fun c c' => by
        refine Prod.ext ?_ rfl
        funext i
        simp only [Pi.add_apply, Prod.fst_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        refine Prod.ext ?_ rfl
        funext i
        simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr (fun c hc => ?_)
    have h1 : (fun i => ∑ j, c j * x j i) = 0 := congrArg Prod.fst hc
    have h2 : c ⟨0, hpos⟩ = 0 := congrArg Prod.snd hc
    exact p452_neg x hG c (fun i => congrFun h1 i) ⟨0, hpos⟩ h2
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self] at h
  exact h

-- MODULE 5: the regular simplex (explicit coordinates)
theorem p452_cnt (m : ℕ) (h1 : 1 ≤ m) : ∀ d : ℕ, m ≤ d + 1 →
    ∑ i ∈ Finset.range d, (if i + 1 < m then (1 : ℝ) else 0) = (m : ℝ) - 1 := by
  intro d
  induction d with
  | zero =>
    intro h
    have hm : m = 1 := by omega
    subst hm
    rw [Finset.sum_range_zero]
    norm_num
  | succ d ih =>
    intro h
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge (d + 1) m with hlt | hge
    · have hm : m = d + 2 := by omega
      subst hm
      rw [if_pos hlt, Finset.sum_congr rfl (fun i hi => if_pos (by have := Finset.mem_range.mp hi; omega)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    · rw [if_neg (by omega), add_zero]
      exact ih hge

theorem p452_cntF (d m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) :
    ∑ i : Fin d, (if i.val + 1 < m then (1 : ℝ) else 0) = (m : ℝ) - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < m then (1 : ℝ) else 0) d]
  exact p452_cnt m h1 d h2

theorem p452_one (d j0 : ℕ) (hj0 : j0 < d) : ∑ i : Fin d, (if i.val = j0 then (1 : ℝ) else 0) = 1 := by
  have e : ∀ i : Fin d, (i.val = j0) ↔ (i = ⟨j0, hj0⟩) := fun i => by rw [Fin.ext_iff]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem p452_sum1 (d m j0 : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) (hj : j0 + 1 < m) (p c : ℝ) :
    ∑ i : Fin d, ((if i.val = j0 then p else 0) - (if i.val + 1 < m then c else 0)) ^ 2 =
      p ^ 2 - 2 * p * c + c ^ 2 * ((m : ℝ) - 1) := by
  have e : ∀ i : Fin d, ((if i.val = j0 then p else 0) - (if i.val + 1 < m then c else 0)) ^ 2 =
      (p ^ 2 - 2 * p * c) * (if i.val = j0 then (1 : ℝ) else 0) + c ^ 2 * (if i.val + 1 < m then (1 : ℝ) else 0) := by
    intro i
    by_cases ha : i.val = j0
    · rw [if_pos ha, if_pos ha, if_pos (by omega), if_pos (by omega)]
      ring
    · rw [if_neg ha, if_neg ha]
      by_cases hb : i.val + 1 < m
      · rw [if_pos hb, if_pos hb]
        ring
      · rw [if_neg hb, if_neg hb]
        ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    p452_one d j0 (by omega), p452_cntF d m h1 h2]
  ring

theorem p452_sum2 (d m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) (c : ℝ) :
    ∑ i : Fin d, (if i.val + 1 < m then c else 0) ^ 2 = c ^ 2 * ((m : ℝ) - 1) := by
  have e : ∀ i : Fin d, (if i.val + 1 < m then c else 0) ^ 2 = c ^ 2 * (if i.val + 1 < m then (1 : ℝ) else 0) := by
    intro i
    by_cases hb : i.val + 1 < m
    · rw [if_pos hb, if_pos hb]
      ring
    · rw [if_neg hb, if_neg hb]
      ring
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, p452_cntF d m h1 h2]

theorem p452_sum3 (d j0 j1 : ℕ) (h0 : j0 < d) (h1 : j1 < d) (hne : j0 ≠ j1) (p : ℝ) (f : Fin d → ℝ) :
    ∑ i : Fin d, (((if i.val = j0 then p else 0) - f i) - ((if i.val = j1 then p else 0) - f i)) ^ 2 = 2 * p ^ 2 := by
  have e : ∀ i : Fin d, (((if i.val = j0 then p else 0) - f i) - ((if i.val = j1 then p else 0) - f i)) ^ 2 =
      p ^ 2 * (if i.val = j0 then (1 : ℝ) else 0) + p ^ 2 * (if i.val = j1 then (1 : ℝ) else 0) := by
    intro i
    by_cases ha : i.val = j0
    · rw [if_pos ha, if_pos ha, if_neg (by omega), if_neg (by omega)]
      ring
    · rw [if_neg ha, if_neg ha]
      by_cases hb : i.val = j1
      · rw [if_pos hb, if_pos hb]
        ring
      · rw [if_neg hb, if_neg hb]
        ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    p452_one d j0 h0, p452_one d j1 h1]
  ring

theorem p452_sum4 (d m j0 : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) (hj : j0 + 1 < m) (p c e : ℝ) :
    ∑ i : Fin d, (((if i.val = j0 then p else 0) - (if i.val + 1 < m then c else 0)) -
      (if i.val + 1 < m then e else 0)) ^ 2 = p ^ 2 - 2 * p * (c + e) + (c + e) ^ 2 * ((m : ℝ) - 1) := by
  rw [← p452_sum1 d m j0 h1 h2 hj p (c + e)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hb : i.val + 1 < m
  · rw [if_pos hb, if_pos hb, if_pos hb]
    ring
  · rw [if_neg hb, if_neg hb, if_neg hb]
    ring

theorem p452_alg1 (q r M : ℝ) (hq : q ^ 2 = 2) (hr : r ^ 2 = M) (hr0 : 0 < r) :
    q ^ 2 - 2 * q * (q / (r * (r + 1))) + (q / (r * (r + 1))) ^ 2 * (M - 1) = 2 - 2 / M := by
  subst hr
  have h : q ^ 2 - 2 * q * (q / (r * (r + 1))) + (q / (r * (r + 1))) ^ 2 * (r ^ 2 - 1) = q ^ 2 * (1 - 1 / r ^ 2) := by
    field_simp
    ring
  rw [h, hq]
  ring

theorem p452_alg2 (q r M : ℝ) (hq : q ^ 2 = 2) (hr : r ^ 2 = M) (hr0 : 0 < r) :
    (-(q / r)) ^ 2 * (M - 1) = 2 - 2 / M := by
  subst hr
  have h : (-(q / r)) ^ 2 * (r ^ 2 - 1) = q ^ 2 * (1 - 1 / r ^ 2) := by
    field_simp
  rw [h, hq]
  ring

theorem p452_alg3 (q r M : ℝ) (hq : q ^ 2 = 2) (hr : r ^ 2 = M) (hr0 : 0 < r) :
    q ^ 2 - 2 * q * (q / (r * (r + 1)) + -(q / r)) + (q / (r * (r + 1)) + -(q / r)) ^ 2 * (M - 1) = 4 := by
  subst hr
  have h : q ^ 2 - 2 * q * (q / (r * (r + 1)) + -(q / r)) + (q / (r * (r + 1)) + -(q / r)) ^ 2 * (r ^ 2 - 1) =
      q ^ 2 * 2 := by
    field_simp
    ring
  rw [h, hq]
  norm_num

noncomputable def p452_y (m d : ℕ) (j : Fin m) (i : Fin d) : ℝ :=
  if j.val + 1 < m then
    (if i.val = j.val then Real.sqrt 2 else 0) -
      (if i.val + 1 < m then Real.sqrt 2 / (Real.sqrt m * (Real.sqrt m + 1)) else 0)
  else (if i.val + 1 < m then -(Real.sqrt 2 / Real.sqrt m) else 0)

theorem p452_norm (m d : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) (j : Fin m) :
    ∑ i : Fin d, (p452_y m d j i) ^ 2 = 2 - 2 / (m : ℝ) := by
  have hq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hr0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast h1)
  by_cases hj : j.val + 1 < m
  · simp only [p452_y, if_pos hj]
    rw [p452_sum1 d m j.val h1 h2 hj]
    exact p452_alg1 _ _ _ hq hr hr0
  · simp only [p452_y, if_neg hj]
    rw [p452_sum2 d m h1 h2]
    exact p452_alg2 _ _ _ hq hr hr0

theorem p452_dist1 (m d : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) (j l : Fin m) (hj : j.val + 1 < m)
    (hl : ¬ (l.val + 1 < m)) : ∑ i : Fin d, (p452_y m d j i - p452_y m d l i) ^ 2 = 4 := by
  have hq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hr0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast h1)
  simp only [p452_y, if_pos hj, if_neg hl]
  rw [p452_sum4 d m j.val h1 h2 hj]
  exact p452_alg3 _ _ _ hq hr hr0

theorem p452_dist (m d : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ d + 1) (j l : Fin m) (hjl : j ≠ l) :
    ∑ i : Fin d, (p452_y m d j i - p452_y m d l i) ^ 2 = 4 := by
  have hq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  by_cases hj : j.val + 1 < m
  · by_cases hl : l.val + 1 < m
    · simp only [p452_y, if_pos hj, if_pos hl]
      rw [p452_sum3 d j.val l.val (by omega) (by omega) hv, hq]
      norm_num
    · exact p452_dist1 m d h1 h2 j l hj hl
  · by_cases hl : l.val + 1 < m
    · rw [← p452_dist1 m d h1 h2 l j hl hj]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · have := j.2
      have := l.2
      omega

theorem p452_simplex (d m : ℕ) (s : ℝ) (hs1 : 1 ≤ s) (hm : m ≤ d + 1) (h2 : (m : ℝ) * (2 - s ^ 2) ≤ 2) :
    feasible (fun _ : Fin d => s) m := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hs0 : 0 < s := by linarith
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
  refine ⟨fun j i => p452_y m d j i / s, ?_, ?_⟩
  · intro j
    have e : lengthsq (fun i => p452_y m d j i / s) = (∑ i, (p452_y m d j i) ^ 2) / s ^ 2 := by
      unfold lengthsq
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by rw [div_pow])
    rw [e, p452_norm m d hpos hm j, div_le_one (by positivity)]
    have h3 : 2 / (m : ℝ) * (m : ℝ) = 2 := by
      field_simp
    have h4 : 0 ≤ 2 / (m : ℝ) := by positivity
    nlinarith
  · intro j l hjl
    have e : dsq (fun _ : Fin d => s) (fun i => p452_y m d j i / s) (fun i => p452_y m d l i / s) =
        ∑ i, (p452_y m d j i - p452_y m d l i) ^ 2 := by
      unfold dsq
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    rw [e, p452_dist m d hpos hm j l hjl]

end Mo482810Corrected

open OMA.S_mo_482810 Mo482810Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_482810.main := by
  refine ⟨fun d a m => ⟨⟨fun hf k => p452_fwd a m hf k, p452_bwd a m⟩, fun R hR hf => p452_mom a m R hR hf⟩, ?_⟩
  intro d m s hs1 hs2
  constructor
  · intro hf
    exact ⟨p452_card s m hs1 hs2 hf, p452_mom _ m s (fun _ => by rw [abs_of_nonneg (by linarith)]) hf⟩
  · rintro ⟨h1, h2⟩
    exact p452_simplex d m s hs1 h1 h2
