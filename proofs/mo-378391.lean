import OMAStatements.S_mo_378391

import Mathlib

/-!
# mo-378391: 2k - 2 distances determine k points of the plane; five do not determine four

First part: take an anchor of least x-coordinate, all pairs with it, the pairs of consecutive directions and the
extreme pair. Norms are fixed by the anchor pairs; the angles between consecutive directions are fixed, and the fixed
angle of the extreme pair forces equality in the triangle inequality for angles, hence all angles agree.
Second part: at most five pairs miss a pair (a, b); reflect a in the line through the other two points.
-/

namespace Mo378391Corrected
open OMA.S_mo_378391

theorem p538_inner2 (u v : EuclideanSpace ℝ (Fin 2)) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem p538_normsq2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem p538_cs (w : EuclideanSpace ℝ (Fin 2)) (hw : w ≠ 0) (hw0 : 0 ≤ w 0) :
    Real.cos (Real.arcsin (w 1 / ‖w‖)) = w 0 / ‖w‖ ∧ Real.sin (Real.arcsin (w 1 / ‖w‖)) = w 1 / ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := p538_normsq2 w
  constructor
  · rw [Real.cos_arcsin]
    have hn2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn)
    have h1 : 1 - (w 1 / ‖w‖) ^ 2 = (w 0 / ‖w‖) ^ 2 := by
      rw [div_pow, div_pow, eq_div_iff hn2, sub_mul, one_mul, div_mul_cancel₀ _ hn2]
      linarith
    rw [h1]
    exact Real.sqrt_sq (div_nonneg hw0 hn.le)
  · have h2 : w 1 ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (w 0)]
    have h3 := abs_le_of_sq_le_sq' h2 hn.le
    apply Real.sin_arcsin
    · rw [le_div_iff₀ hn]
      linarith [h3.1]
    · rw [div_le_one hn]
      exact h3.2

theorem p538_ang (u v : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (hv : v ≠ 0) (hu0 : 0 ≤ u 0) (hv0 : 0 ≤ v 0) :
    InnerProductGeometry.angle u v = |Real.arcsin (u 1 / ‖u‖) - Real.arcsin (v 1 / ‖v‖)| := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨hcu, hsu⟩ := p538_cs u hu hu0
  obtain ⟨hcv, hsv⟩ := p538_cs v hv hv0
  have h1 : inner ℝ u v / (‖u‖ * ‖v‖)
      = Real.cos |Real.arcsin (u 1 / ‖u‖) - Real.arcsin (v 1 / ‖v‖)| := by
    rw [Real.cos_abs, Real.cos_sub, hcu, hsu, hcv, hsv, p538_inner2, div_mul_div_comm, div_mul_div_comm,
      ← add_div]
  have h2 : InnerProductGeometry.angle u v = Real.arccos (inner ℝ u v / (‖u‖ * ‖v‖)) := rfl
  rw [h2, h1]
  apply Real.arccos_cos (abs_nonneg _)
  rw [abs_le]
  have a1 := Real.arcsin_le_pi_div_two (u 1 / ‖u‖)
  have a2 := Real.neg_pi_div_two_le_arcsin (u 1 / ‖u‖)
  have a3 := Real.arcsin_le_pi_div_two (v 1 / ‖v‖)
  have a4 := Real.neg_pi_div_two_le_arcsin (v 1 / ‖v‖)
  constructor <;> linarith

theorem p538_dist2 (x y : EuclideanSpace ℝ (Fin 2)) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, p538_normsq2]
  simp only [PiLp.sub_apply]

theorem p538_angle_of_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b c d : V)
    (h1 : ‖a‖ = ‖c‖) (h2 : ‖b‖ = ‖d‖) (h3 : ‖a - b‖ = ‖c - d‖) :
    InnerProductGeometry.angle a b = InnerProductGeometry.angle c d := by
  have e1 : InnerProductGeometry.angle a b = Real.arccos (inner ℝ a b / (‖a‖ * ‖b‖)) := rfl
  have e2 : InnerProductGeometry.angle c d = Real.arccos (inner ℝ c d / (‖c‖ * ‖d‖)) := rfl
  rw [e1, e2, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two a b,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two c d, h1, h2, h3]

theorem p538_norm_of_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b c d : V)
    (h1 : ‖a‖ = ‖c‖) (h2 : ‖b‖ = ‖d‖)
    (h3 : InnerProductGeometry.angle a b = InnerProductGeometry.angle c d) : ‖a - b‖ = ‖c - d‖ := by
  apply (sq_eq_sq₀ (norm_nonneg (a - b)) (norm_nonneg (c - d))).mp
  rw [norm_sub_sq_real a b, norm_sub_sq_real c d, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm a b,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm c d, h1, h2, h3]

theorem p538_chain {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} (v : Fin k → V)
    (key : Fin k → ℝ) (T0 : Finset (Fin k)) (hv : ∀ i ∈ T0, v i ≠ 0)
    (hadd : ∀ i ∈ T0, ∀ j ∈ T0, ∀ l ∈ T0, key i ≤ key j → key j ≤ key l →
      InnerProductGeometry.angle (v i) (v l)
        = InnerProductGeometry.angle (v i) (v j) + InnerProductGeometry.angle (v j) (v l))
    (T : Finset (Fin k)) : T ⊆ T0 →
    ∃ E : Finset (Fin k × Fin k), E.card ≤ T.card - 1 ∧
      ∀ w : Fin k → V, (∀ i ∈ T0, w i ≠ 0) →
        (∀ e ∈ E, InnerProductGeometry.angle (w e.1) (w e.2) = InnerProductGeometry.angle (v e.1) (v e.2)) →
        ∀ i ∈ T, ∀ j ∈ T, InnerProductGeometry.angle (w i) (w j) ≤ InnerProductGeometry.angle (v i) (v j) := by
  induction T using Finset.induction_on_max_value key with
  | empty =>
    intro _
    exact ⟨∅, Nat.zero_le _, fun w _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert n T hn hmax ih =>
    intro hsub
    have hnT0 : n ∈ T0 := hsub (Finset.mem_insert_self n T)
    have hTT0 : T ⊆ T0 := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    obtain ⟨E, hEc, hE⟩ := ih hTT0
    have hself : ∀ w : Fin k → V, (∀ i ∈ T0, w i ≠ 0) →
        InnerProductGeometry.angle (w n) (w n) ≤ InnerProductGeometry.angle (v n) (v n) := by
      intro w hw
      rw [InnerProductGeometry.angle_self (hw n hnT0), InnerProductGeometry.angle_self (hv n hnT0)]
    have c2 : (insert n T).card = T.card + 1 := Finset.card_insert_of_notMem hn
    rcases T.eq_empty_or_nonempty with hT | hT
    · refine ⟨E, by omega, ?_⟩
      intro w hw hwE i hi j hj
      rw [hT] at hi hj
      rcases Finset.mem_insert.mp hi with h1 | h1
      · rcases Finset.mem_insert.mp hj with h2 | h2
        · rw [h1, h2]
          exact hself w hw
        · exact absurd h2 (Finset.notMem_empty j)
      · exact absurd h1 (Finset.notMem_empty i)
    · obtain ⟨h, hhT, hhmax⟩ := Finset.exists_max_image T key hT
      have hhT0 : h ∈ T0 := hTT0 hhT
      refine ⟨insert (h, n) E, ?_, ?_⟩
      · have c1 := Finset.card_insert_le (h, n) E
        have c3 : 0 < T.card := Finset.card_pos.mpr hT
        omega
      · intro w hw hwE
        have hwE' : ∀ e ∈ E, InnerProductGeometry.angle (w e.1) (w e.2)
            = InnerProductGeometry.angle (v e.1) (v e.2) := fun e he => hwE e (Finset.mem_insert_of_mem he)
        have hhn : InnerProductGeometry.angle (w h) (w n) = InnerProductGeometry.angle (v h) (v n) :=
          hwE (h, n) (Finset.mem_insert_self (h, n) E)
        have ihw := hE w hw hwE'
        have key1 : ∀ i ∈ T, InnerProductGeometry.angle (w i) (w n) ≤ InnerProductGeometry.angle (v i) (v n) := by
          intro i hi
          have t1 := InnerProductGeometry.angle_le_angle_add_angle (w i) (w h) (w n)
          have t2 := ihw i hi h hhT
          have t3 := hadd i (hTT0 hi) h hhT0 n hnT0 (hhmax i hi) (hmax h hhT)
          linarith
        intro i hi j hj
        rcases Finset.mem_insert.mp hi with h1 | h1
        · rcases Finset.mem_insert.mp hj with h2 | h2
          · rw [h1, h2]
            exact hself w hw
          · rw [h1, InnerProductGeometry.angle_comm (w n) (w j), InnerProductGeometry.angle_comm (v n) (v j)]
            exact key1 j h2
        · rcases Finset.mem_insert.mp hj with h2 | h2
          · rw [h2]
            exact key1 i h1
          · exact ihw i h1 j h2

theorem p538_close {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} (v w : Fin k → V)
    (key : Fin k → ℝ) (T : Finset (Fin k))
    (hadd : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, key i ≤ key j → key j ≤ key l →
      InnerProductGeometry.angle (v i) (v l)
        = InnerProductGeometry.angle (v i) (v j) + InnerProductGeometry.angle (v j) (v l))
    (hle : ∀ i ∈ T, ∀ j ∈ T, InnerProductGeometry.angle (w i) (w j) ≤ InnerProductGeometry.angle (v i) (v j))
    (lo hi : Fin k) (hlo : lo ∈ T) (hhi : hi ∈ T) (hlo' : ∀ x ∈ T, key lo ≤ key x)
    (hhi' : ∀ x ∈ T, key x ≤ key hi)
    (hc : InnerProductGeometry.angle (w lo) (w hi) = InnerProductGeometry.angle (v lo) (v hi)) :
    ∀ i ∈ T, ∀ j ∈ T, InnerProductGeometry.angle (w i) (w j) = InnerProductGeometry.angle (v i) (v j) := by
  have hmain : ∀ i ∈ T, ∀ j ∈ T, key i ≤ key j →
      InnerProductGeometry.angle (w i) (w j) = InnerProductGeometry.angle (v i) (v j) := by
    intro i hi' j hj hij
    have a1 := hadd lo hlo i hi' hi hhi (hlo' i hi') (hhi' i hi')
    have a2 := hadd i hi' j hj hi hhi hij (hhi' j hj)
    have t1 := InnerProductGeometry.angle_le_angle_add_angle (w lo) (w i) (w hi)
    have t2 := InnerProductGeometry.angle_le_angle_add_angle (w i) (w j) (w hi)
    have b1 := hle lo hlo i hi'
    have b2 := hle j hj hi hhi
    have b3 := hle i hi' j hj
    linarith
  intro i hi' j hj
  rcases le_total (key i) (key j) with h | h
  · exact hmain i hi' j hj h
  · rw [InnerProductGeometry.angle_comm (w i) (w j), InnerProductGeometry.angle_comm (v i) (v j)]
    exact hmain j hj i hi' h

theorem p538_sym {k : ℕ} (R : Finset (Fin k × Fin k)) :
    ∃ S : Finset (Fin k × Fin k), (∀ e ∈ S, e.1 < e.2) ∧ S.card ≤ R.card ∧
      ∀ p q : Fin k → EuclideanSpace ℝ (Fin 2), (∀ e ∈ S, dist (q e.1) (q e.2) = dist (p e.1) (p e.2)) →
        ∀ e ∈ R, dist (q e.1) (q e.2) = dist (p e.1) (p e.2) := by
  classical
  refine ⟨Finset.filter (fun e : Fin k × Fin k => e.1 < e.2)
    (Finset.image (fun e : Fin k × Fin k => if e.1 < e.2 then e else (e.2, e.1)) R), ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · exact le_trans (Finset.card_filter_le _ _) Finset.card_image_le
  · intro p q h e he
    rcases lt_trichotomy e.1 e.2 with h1 | h1 | h1
    · exact h e (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, he, if_pos h1⟩, h1⟩)
    · rw [h1, dist_self, dist_self]
    · have h2 := h (e.2, e.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, he, if_neg (not_lt.mpr (le_of_lt h1))⟩, h1⟩)
      rw [dist_comm (q e.1) (q e.2), dist_comm (p e.1) (p e.2)]
      exact h2

theorem p538_partA (k : ℕ) (hk : 2 ≤ k) (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ∃ S : Finset (Fin k × Fin k), (∀ e ∈ S, e.1 < e.2) ∧ S.card ≤ 2 * k - 2 ∧
      ∀ q : Fin k → EuclideanSpace ℝ (Fin 2),
        (∀ e ∈ S, dist (q e.1) (q e.2) = dist (p e.1) (p e.2)) →
        ∀ i j, dist (q i) (q j) = dist (p i) (p j) := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) (fun i => p i 0)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v, hvdef⟩ : ∃ v : Fin k → EuclideanSpace ℝ (Fin 2), ∀ i, v i = p i - p a :=
    ⟨fun i => p i - p a, fun _ => rfl⟩
  obtain ⟨key, hkey⟩ : ∃ key : Fin k → ℝ, ∀ i, key i = Real.arcsin (v i 1 / ‖v i‖) :=
    ⟨fun i => Real.arcsin (v i 1 / ‖v i‖), fun _ => rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : Finset (Fin k), ∀ i, i ∈ T0 ↔ v i ≠ 0 :=
    ⟨Finset.filter (fun i => v i ≠ 0) Finset.univ, fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  have hx : ∀ i, 0 ≤ v i 0 := by
    intro i
    have h1 : p a 0 ≤ p i 0 := ha i (Finset.mem_univ i)
    rw [hvdef, PiLp.sub_apply]
    linarith
  have hva : v a = 0 := by rw [hvdef, sub_self]
  have haT : a ∉ T0 := fun h => (hT0 a).mp h hva
  have hvT : ∀ i ∈ T0, v i ≠ 0 := fun i hi => (hT0 i).mp hi
  have hadd : ∀ i ∈ T0, ∀ j ∈ T0, ∀ l ∈ T0, key i ≤ key j → key j ≤ key l →
      InnerProductGeometry.angle (v i) (v l)
        = InnerProductGeometry.angle (v i) (v j) + InnerProductGeometry.angle (v j) (v l) := by
    intro i hi j hj l hl h1 h2
    rw [p538_ang (v i) (v l) (hvT i hi) (hvT l hl) (hx i) (hx l),
      p538_ang (v i) (v j) (hvT i hi) (hvT j hj) (hx i) (hx j),
      p538_ang (v j) (v l) (hvT j hj) (hvT l hl) (hx j) (hx l), ← hkey i, ← hkey j, ← hkey l,
      abs_of_nonpos (sub_nonpos.mpr (le_trans h1 h2)), abs_of_nonpos (sub_nonpos.mpr h1),
      abs_of_nonpos (sub_nonpos.mpr h2)]
    ring
  obtain ⟨E, hEc, hE⟩ := p538_chain v key T0 hvT hadd T0 (Finset.Subset.refl T0)
  obtain ⟨ilo, ihi, hlohi⟩ : ∃ ilo ihi : Fin k, T0.Nonempty →
      (ilo ∈ T0 ∧ ihi ∈ T0 ∧ (∀ x ∈ T0, key ilo ≤ key x) ∧ ∀ x ∈ T0, key x ≤ key ihi) := by
    by_cases hne : T0.Nonempty
    · obtain ⟨l1, h1, h2⟩ := Finset.exists_min_image T0 key hne
      obtain ⟨l2, h3, h4⟩ := Finset.exists_max_image T0 key hne
      exact ⟨l1, l2, fun _ => ⟨h1, h3, h2, h4⟩⟩
    · exact ⟨a, a, fun h => absurd h hne⟩
  have hT0c : T0.card ≤ k - 1 := by
    have h1 : T0 ⊆ Finset.univ.erase a :=
      fun x hx => Finset.mem_erase.mpr ⟨fun h => haT (h ▸ hx), Finset.mem_univ x⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  obtain ⟨A, hAc, hA⟩ : ∃ A : Finset (Fin k × Fin k), A.card ≤ k - 1 ∧ ∀ i, i ≠ a → (a, i) ∈ A := by
    refine ⟨Finset.image (fun i : Fin k => (a, i)) (Finset.univ.erase a), ?_, ?_⟩
    · have h2 := Finset.card_image_le (s := Finset.univ.erase a) (f := fun i : Fin k => (a, i))
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    · intro i hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
  obtain ⟨S, hS1, hS2, hS3⟩ := p538_sym ((A ∪ E) ∪ {(ilo, ihi)})
  refine ⟨S, hS1, ?_, ?_⟩
  · have c1 := Finset.card_union_le (A ∪ E) {(ilo, ihi)}
    have c2 := Finset.card_union_le A E
    have c4 : ({(ilo, ihi)} : Finset (Fin k × Fin k)).card = 1 := Finset.card_singleton (ilo, ihi)
    omega
  · intro q hq
    have hR := hS3 p q hq
    have hA' : ∀ i, i ≠ a → dist (q a) (q i) = dist (p a) (p i) := fun i hi =>
      hR (a, i) (Finset.mem_union_left _ (Finset.mem_union_left _ (hA i hi)))
    have hEd : ∀ e ∈ E, dist (q e.1) (q e.2) = dist (p e.1) (p e.2) := fun e he =>
      hR e (Finset.mem_union_left _ (Finset.mem_union_right _ he))
    have hlh : dist (q ilo) (q ihi) = dist (p ilo) (p ihi) :=
      hR (ilo, ihi) (Finset.mem_union_right _ (Finset.mem_singleton_self (ilo, ihi)))
    obtain ⟨w, hwdef⟩ : ∃ w : Fin k → EuclideanSpace ℝ (Fin 2), ∀ i, w i = q i - q a :=
      ⟨fun i => q i - q a, fun _ => rfl⟩
    have hn : ∀ i, ‖w i‖ = ‖v i‖ := by
      intro i
      by_cases hia : i = a
      · rw [hwdef, hvdef, hia, sub_self, sub_self]
      · have h1 := hA' i hia
        rw [dist_comm (q a) (q i), dist_comm (p a) (p i), dist_eq_norm, dist_eq_norm] at h1
        rw [hwdef, hvdef]
        exact h1
    have hsub : ∀ i j, dist (q i) (q j) = ‖w i - w j‖ := by
      intro i j
      rw [hwdef i, hwdef j, sub_sub_sub_cancel_right, dist_eq_norm]
    have hsubp : ∀ i j, dist (p i) (p j) = ‖v i - v j‖ := by
      intro i j
      rw [hvdef i, hvdef j, sub_sub_sub_cancel_right, dist_eq_norm]
    have hang : ∀ i j, dist (q i) (q j) = dist (p i) (p j) →
        InnerProductGeometry.angle (w i) (w j) = InnerProductGeometry.angle (v i) (v j) := by
      intro i j h
      rw [hsub, hsubp] at h
      exact p538_angle_of_norm (w i) (w j) (v i) (v j) (hn i) (hn j) h
    have hzero : ∀ i, v i = 0 → w i = 0 := by
      intro i h0
      have h1 := hn i
      rw [h0, norm_zero] at h1
      exact norm_eq_zero.mp h1
    have hw : ∀ i ∈ T0, w i ≠ 0 := by
      intro i hi h0
      have h1 := hn i
      rw [h0, norm_zero] at h1
      exact hvT i hi (norm_eq_zero.mp h1.symm)
    have hle := hE w hw (fun e he => hang e.1 e.2 (hEd e he))
    intro i j
    rw [hsub, hsubp]
    by_cases hi' : i ∈ T0
    · by_cases hj : j ∈ T0
      · obtain ⟨h1, h2, h3, h4⟩ := hlohi ⟨i, hi'⟩
        have heq := p538_close v w key T0 hadd hle ilo ihi h1 h2 h3 h4 (hang ilo ihi hlh)
        exact p538_norm_of_angle (w i) (w j) (v i) (v j) (hn i) (hn j) (heq i hi' j hj)
      · have hvj : v j = 0 := by
          by_contra h
          exact hj ((hT0 j).mpr h)
        rw [hvj, hzero j hvj, sub_zero, sub_zero]
        exact hn i
    · have hvi : v i = 0 := by
        by_contra h
        exact hi' ((hT0 i).mpr h)
      rw [hvi, hzero i hvi, zero_sub, zero_sub, norm_neg, norm_neg]
      exact hn j

theorem p538_col (x c d : EuclideanSpace ℝ (Fin 2))
    (h : (x 0 - c 0) * (d 1 - c 1) = (x 1 - c 1) * (d 0 - c 0)) : Collinear ℝ {x, c, d} := by
  by_cases hN : (d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2 = 0
  · have hdc : d = c := dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by rw [p538_dist2]; exact hN))
    rw [hdc, Set.pair_eq_singleton]
    exact collinear_pair ℝ x c
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r * ((d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2)
        = (x 0 - c 0) * (d 0 - c 0) + (x 1 - c 1) * (d 1 - c 1) := ⟨_, div_mul_cancel₀ _ hN⟩
    have hc : c ∈ ({x, c, d} : Set (EuclideanSpace ℝ (Fin 2))) :=
      Set.mem_insert_of_mem x (Set.mem_insert c {d})
    rw [collinear_iff_of_mem hc]
    refine ⟨d - c, ?_⟩
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h1 | h1 | h1
    · refine ⟨r, ?_⟩
      rw [h1]
      have e0 : (x 0 - (r * (d 0 - c 0) + c 0)) = 0 := by
        have h2 : (x 0 - (r * (d 0 - c 0) + c 0)) * ((d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2) = 0 := by
          linear_combination (d 1 - c 1) * h - (d 0 - c 0) * hr
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd h3 hN
      have e1 : (x 1 - (r * (d 1 - c 1) + c 1)) = 0 := by
        have h2 : (x 1 - (r * (d 1 - c 1) + c 1)) * ((d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2) = 0 := by
          linear_combination (-(d 0 - c 0)) * h - (d 1 - c 1) * hr
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd h3 hN
      apply dist_eq_zero.mp
      apply (pow_eq_zero_iff two_ne_zero).mp
      rw [p538_dist2]
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [e0, e1]
      norm_num
    · exact ⟨0, by rw [h1, zero_smul, zero_vadd]⟩
    · exact ⟨1, by rw [h1, one_smul, vadd_eq_add, sub_add_cancel]⟩

theorem p538_refl (a b c d : EuclideanSpace ℝ (Fin 2)) (ha : ¬ Collinear ℝ {a, c, d})
    (hb : ¬ Collinear ℝ {b, c, d}) :
    ∃ a' : EuclideanSpace ℝ (Fin 2), dist a' c = dist a c ∧ dist a' d = dist a d ∧ dist a' b ≠ dist a b := by
  have hN : (d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2 ≠ 0 := by
    intro h0
    have hdc : d = c := dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (by rw [p538_dist2]; exact h0))
    apply ha
    rw [hdc, Set.pair_eq_singleton]
    exact collinear_pair ℝ a c
  have hha : (a 0 - c 0) * (d 1 - c 1) - (a 1 - c 1) * (d 0 - c 0) ≠ 0 :=
    fun h => ha (p538_col a c d (by linarith))
  have hhb : (b 0 - c 0) * (d 1 - c 1) - (b 1 - c 1) * (d 0 - c 0) ≠ 0 :=
    fun h => hb (p538_col b c d (by linarith))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * ((d 0 - c 0) ^ 2 + (d 1 - c 1) ^ 2)
      = 2 * ((a 0 - c 0) * (d 1 - c 1) - (a 1 - c 1) * (d 0 - c 0)) := ⟨_, div_mul_cancel₀ _ hN⟩
  obtain ⟨a', h0, h1⟩ : ∃ a' : EuclideanSpace ℝ (Fin 2),
      a' 0 = a 0 - t * (d 1 - c 1) ∧ a' 1 = a 1 + t * (d 0 - c 0) :=
    ⟨!₂[a 0 - t * (d 1 - c 1), a 1 + t * (d 0 - c 0)], rfl, rfl⟩
  refine ⟨a', ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [p538_dist2, p538_dist2, h0, h1]
    linear_combination t * ht
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [p538_dist2, p538_dist2, h0, h1]
    linear_combination t * ht
  · intro heq
    have h2 : dist a' b ^ 2 = dist a b ^ 2 := by rw [heq]
    rw [p538_dist2, p538_dist2, h0, h1] at h2
    have h3 : t * ((b 0 - c 0) * (d 1 - c 1) - (b 1 - c 1) * (d 0 - c 0)) = 0 := by
      linear_combination (1 / 2) * h2 - (t / 2) * ht
    rcases mul_eq_zero.mp h3 with h4 | h4
    · apply hha
      rw [h4, zero_mul] at ht
      linarith
    · exact hhb h4

theorem p538_cov : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem p538_partB_gen (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → ¬ Collinear ℝ {p i, p j, p l})
    (S : Finset (Fin 4 × Fin 4)) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h1 : (a, b) ∉ S) (h2 : (b, a) ∉ S) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ e ∈ S, dist (q e.1) (q e.2) = dist (p e.1) (p e.2)) ∧ ∃ i j, dist (q i) (q j) ≠ dist (p i) (p j) := by
  obtain ⟨a', r1, r2, r3⟩ := p538_refl (p a) (p b) (p c) (p d) (hp a c d hac had hcd) (hp b c d hbc hbd hcd)
  have hcov := p538_cov a b c d hab hac had hbc hbd hcd
  have qa : Function.update p a a' a = a' := Function.update_self a a' p
  have qo : ∀ x, x ≠ a → Function.update p a a' x = p x := fun x hx => Function.update_of_ne hx a' p
  refine ⟨Function.update p a a', ?_, a, b, ?_⟩
  · intro e he
    obtain ⟨e1, e2⟩ := e
    show dist (Function.update p a a' e1) (Function.update p a a' e2) = dist (p e1) (p e2)
    by_cases h1a : e1 = a
    · by_cases h2a : e2 = a
      · rw [h1a, h2a, dist_self, dist_self]
      · rw [h1a, qa, qo e2 h2a]
        rcases hcov e2 with h | h | h | h
        · exact absurd h h2a
        · rw [h1a, h] at he
          exact absurd he h1
        · rw [h]
          exact r1
        · rw [h]
          exact r2
    · by_cases h2a : e2 = a
      · rw [h2a, qa, qo e1 h1a, dist_comm (p e1) a', dist_comm (p e1) (p a)]
        rcases hcov e1 with h | h | h | h
        · exact absurd h h1a
        · rw [h, h2a] at he
          exact absurd he h2
        · rw [h]
          exact r1
        · rw [h]
          exact r2
      · rw [qo e1 h1a, qo e2 h2a]
  · rw [qa, qo b (Ne.symm hab)]
    exact r3

theorem p538_partB (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → ¬ Collinear ℝ {p i, p j, p l})
    (S : Finset (Fin 4 × Fin 4)) (hS : ∀ e ∈ S, e.1 < e.2) (hc : S.card ≤ 2 * 4 - 3) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ e ∈ S, dist (q e.1) (q e.2) = dist (p e.1) (p e.2)) ∧ ∃ i j, dist (q i) (q j) ≠ dist (p i) (p j) := by
  have h6 : ({((0 : Fin 4), (1 : Fin 4)), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
      : Finset (Fin 4 × Fin 4)).card = 6 := by decide
  have hU : S.card < ({((0 : Fin 4), (1 : Fin 4)), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
      : Finset (Fin 4 × Fin 4)).card := by
    rw [h6]
    omega
  obtain ⟨e, he, heS⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h | h | h | h
  · rw [h] at heS
    exact p538_partB_gen p hp S 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heS (fun h' => absurd (hS _ h') (by decide))
  · rw [h] at heS
    exact p538_partB_gen p hp S 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heS (fun h' => absurd (hS _ h') (by decide))
  · rw [h] at heS
    exact p538_partB_gen p hp S 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heS (fun h' => absurd (hS _ h') (by decide))
  · rw [h] at heS
    exact p538_partB_gen p hp S 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heS (fun h' => absurd (hS _ h') (by decide))
  · rw [h] at heS
    exact p538_partB_gen p hp S 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heS (fun h' => absurd (hS _ h') (by decide))
  · rw [h] at heS
    exact p538_partB_gen p hp S 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heS (fun h' => absurd (hS _ h') (by decide))

end Mo378391Corrected

open OMA.S_mo_378391 Mo378391Corrected in
theorem OMA.solution : type_of% @OMA.S_mo_378391.main := by
  exact ⟨fun k hk p => p538_partA k hk p, fun p hp S hS hc => p538_partB p hp S hS hc⟩
